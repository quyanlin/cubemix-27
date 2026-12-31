"""Generate a storage-only variant of the frozen solver.

The 3393 rows of the packed pruning database and the smaller secondary
databases remain clean, reclaimable file-backed pages. Header replacements
check the original text before applying. This does not rebuild the tables.
"""
from pathlib import Path
from verify_files import verify

for name in ['confirm', 'focus']:
    verify('results/' + name + '/design.sha256')
dest = Path('work/mapped')
dest.mkdir(exist_ok=True, parents=True)


def replace(src, old, new):
    if src.count(old) != 1:
        raise RuntimeError("Unexpected source at " + old)
    return src.replace(old, new)


for name in ['cube.hpp', 'coord.hpp', 'solver.hpp', 'sample.hpp', 'confirm.cpp']:
    (dest/name).write_bytes((Path('src')/name).read_bytes())

fast = Path("src/fast.hpp").read_text()
fast = replace(fast, "#include <memory>", """#include <memory>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>""")
fast = replace(fast, "inline u8 *table=nullptr,*fallback=nullptr;", r"""
inline const u8* readonly_map(const std::string &path,size_t n){
    int fd=open(path.c_str(),O_RDONLY);
    if(fd<0)throw std::runtime_error("opening "+path);
    struct stat st{};
    if(fstat(fd,&st)!=0||st.st_size!=static_cast<off_t>(n)){
        close(fd);
        throw std::runtime_error("size of "+path);
    }
    void *p=mmap(nullptr,n,PROT_READ,MAP_PRIVATE,fd,0);
    close(fd);
    if(p==MAP_FAILED)throw std::runtime_error("mapping "+path);
    return static_cast<const u8*>(p);
}
struct Mapped {
    static constexpr size_t width=NE/Dblock;
    static_assert(NE%Dblock==0);
    const u8 *rows[NC];
    inline const u8* operator+(u64 k)const{return rows[k/width]+k%width;}
    inline u8 operator[](u64 k)const{return *(*this+k);}
};
inline Mapped table{};
inline const u8 *fallback=nullptr;""")
fast = replace(fast, "table=mem(u64(NC)*NE/Dblock);fallback=mem(u64(NC)*NE/512);", "(void)nt;")
fast = replace(fast, """    read_file("work/fallback",fallback,u64(NC)*NE/512);
    parallel_for(NC,nt,[](int i,int){
        constexpr size_t n=NE/Dblock;
        read_file("work/table/"+std::to_string(i),table+i*n,n);
    });""", """    fallback=readonly_map("work/fallback",u64(NC)*NE/512);
    for(int i=0;i<NC;++i){
        table.rows[i]=readonly_map("work/table/"+std::to_string(i),Mapped::width);
    }""")
(dest/"fast.hpp").write_text(fast)
bloom = replace(Path("src/bloom.hpp").read_text(), "inline u64* bloom[10];", "inline const u64* bloom[10];")
bloom = replace(bloom, """        bloom[d]=(u64*)mem(size);
        read_file("work/filter"+std::to_string(d),bloom[d],size);""", """        bloom[d]=reinterpret_cast<const u64*>(readonly_map("work/filter"+std::to_string(d),size));""")
(dest/"bloom.hpp").write_text(bloom)
