// Verify the storage-only change on every logical byte of the lookup tables.
// The reference file reader is the one used in the frozen implementation.
// Only one primary row and a small streaming buffer are needed in private RAM.
#include "mapped/bloom.hpp"
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>

namespace {
using namespace rb;

void require(bool ok, const std::string &what) {
    if (!ok) throw std::runtime_error(what);
}

size_t compare_aux(const std::string &path, const void *ptr, size_t length) {
    std::ifstream src(path, std::ios::binary);
    const auto *bytes = static_cast<const u8 *>(ptr);
    std::vector<u8> buffer(1 << 20);
    for (size_t i = 0; i < length; ) {
        auto size = std::min(length - i, buffer.size());
        src.read(reinterpret_cast<char *>(buffer.data()), size);
        require(src.good() && std::memcmp(bytes+i,buffer.data(),size)==0, path);
        i += size;
    }
    require(src.peek()==std::char_traits<char>::eof(),path);
    return length;
}

void compare() {
    constexpr size_t width = size_t(NE) / Dblock;
    static_assert(width * Dblock == NE && width == Mapped::width);
    load(1);
    read_bloom();
    size_t checked = 0;
    std::vector<u8> row(width);
    for (int i=0; i<NC; ++i) {
        std::string name = "work/table/" + std::to_string(i);
        read_file(name, row.data(), width);
        for (size_t k=0; k<width; ++k) {
            if (table[checked+k] != row[k])
                throw std::runtime_error(name+" at byte "+std::to_string(k));
        }
        checked += width;
    }
    std::cout << "Read " << NC << " rows via both access paths. Matched "
              << checked << " indexed bytes.\n" << std::flush;
    checked += compare_aux("work/fallback",fallback,u64(NC)*NE/512);
    for (int d=5; d<=9; ++d)
        checked += compare_aux("work/filter"+std::to_string(d),bloom[d],8ULL<<logw[d]);
    std::cout << "Including fallback and five filters, matched "
              << checked << " bytes.\n";
}
}
int main() {
    try {
        compare();
    } catch (const std::exception &e) {
        std::cerr << "Verification failed in " << e.what() << '\n';
        return 1;
    }
}
