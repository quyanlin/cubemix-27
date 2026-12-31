// Read the generator tables from the unmodified archived C++ implementations.
// Compile once with -DFOUR, once without. No filter is run.
#include <cstdint>
#include <iostream>
#define main archived_main
#ifdef FOUR
#include "quartet.cpp"
#else
#include "global.cpp"
#endif
#undef main

static void number(int x) {
    static_assert(sizeof(int)==4);
    std::cout.write(reinterpret_cast<const char *>(&x),sizeof x);
}
template<class T> static void emit(const T& matrix) {
    number(int(matrix.size()));
    for (const auto& row: matrix)
        std::cout.write(reinterpret_cast<const char *>(row.data()), sizeof(int)*row.size());
}
int main() {
    std::ios::sync_with_stdio(false);
    init_cube();
#ifdef FOUR
    for (int k : {2,4}) {
        auto c=corners(k), e=edges(k);
        emit(c.arcs);
        emit(e.arcs);
        emit(e.labels);
    }
#else
    for(int k=0;k<=6;++k) for(int j=0;j<2;++j) {
        if ((k==0 && j==1) || (k==6 && j==0)) continue;
        Module data(k,j);
        number(k);
        number(j);
        number(int(data.start.size()));
        emit(data.W);
    }
#endif
    return std::cout.good() ? 0 : 1;
}
