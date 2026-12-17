// Screen unordered independent affine rows modulo cap symmetry and row signs.
// Inputs are the native arrays from prepare.py and the common 3-cube table.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
constexpr int K = 363;
constexpr int G = 288;
constexpr int N = 42;
using Mask = std::uint64_t;
using Frame = std::array<int, 5>;
template<typename T, std::size_t Width, std::size_t Height>
using Table = std::array<std::array<T, Width>, Height>;

std::array<std::uint8_t, 1 << 24> accepted;
Table<std::uint8_t, N, K> value;
Table<std::uint8_t, 243, K> addition;
Table<std::uint16_t, K, G> action;
std::array<std::vector<int>, K> to_root;

struct Partition {
    std::array<Mask, 9> slices{};
    int used = 0;
};
Table<Partition, K, K> sections;
Frame rows{};
Table<int, 243, 6> span;
std::array<std::uint64_t, 6> count{};
std::uint64_t passed = 0;

template<typename T>
void read_table(const char *name, T& t) {
    auto *f = std::fopen(name, "rb");
    if (!f || std::fread(&t, sizeof t, 1, f) != 1 || std::fgetc(f) != EOF ||
        std::ferror(f) || std::fclose(f)) {
        std::fprintf(stderr, "Cannot read %s\n", name);
        std::exit(1);
    }
}

void prepare_slices() {
    for (int i = 0; i < K; ++i) {
        for (int j = i + 1; j < K; ++j) {
            auto& p = sections[i][j];
            for (int h = 0; h < N; ++h)
                p.slices[3 * value[i][h] + value[j][h]] |= Mask{1} << h;
            std::sort(p.slices.begin(), p.slices.end(), [](Mask x, Mask y) {
                return std::popcount(x) > std::popcount(y);
            });
            // A failing mask with fewer than four points is a collinear triple.
            for (auto m : p.slices) p.used += std::popcount(m) >= 4;
        }
    }
}

bool smaller(int len, int g) {
    // The first element of the sorted image is the selected orbit minimum.
    // As long as we agree, compute just the next smallest image entry.
    for (int d = 1; d < len; ++d) {
        int next = K;
        for (int h = 0; h < len; ++h) {
            int x = action[g][rows[h]];
            if (x > rows[d - 1]) next = std::min(next, x);
        }
        if (next != rows[d]) return next < rows[d];
    }
    return false;
}

bool canonical(int len) {
    for (int j = 0; j < len; ++j)
        for (int g : to_root[rows[j]])
            if (smaller(len, g)) return false;
    return true;
}

bool pass_slices(int i, int j) {
    std::array<int, 3> rest{};
    int k = 0;
    for (int h = 0; h < 5; ++h)
        if (h != i && h != j) rest[k++] = rows[h];
    const auto& [u, v, w] = rest;
    const auto& p = sections[rows[i]][rows[j]];
    for (int t = 0; t < p.used; ++t) {
        unsigned bits = 0;
        for (Mask m = p.slices[t]; m; m &= m - 1) {
            int a = std::countr_zero(m);
            bits |= 1u << (9 * value[u][a] + 3 * value[v][a] + value[w][a]);
        }
        if (!(accepted[bits >> 3] & (1u << (bits & 7)))) return false;
    }
    return true;
}

void check() {
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            if (!pass_slices(i, j)) return;
    ++passed;
    std::printf("%d %d %d %d %d\n", rows[0], rows[1], rows[2], rows[3], rows[4]);
}

void search(int depth, int start, int len) {
    std::array<bool, 243> dependent{};
    for (int j = 0; j < len; ++j) dependent[span[depth][j]] = true;
    for (int i = start; i < K; ++i) {
        if (dependent[addition[i][0]]) continue;
        rows[depth] = i;
        if (!canonical(depth + 1)) continue;
        ++count[depth + 1];
        if (depth == 4) {
            check();
            continue;
        }
        for (int j = 0; j < len; ++j) {
            int x = span[depth][j], y = addition[i][x];
            span[depth + 1][j] = x;
            span[depth + 1][j + len] = y;
            span[depth + 1][j + 2 * len] = addition[i][y];
        }
        search(depth + 1, i + 1, 3 * len);
    }
}

void enumerate() {
    int previous = -1;
    for (int r = 0; r < K; ++r) {
        int first = K;
        for (const auto& perm : action) first = std::min(first, int(perm[r]));
        if (first < previous) std::abort();
        previous = first;
        if (first != r) continue;
        for (int j = 0; j < K; ++j) {
            to_root[j].clear();
            for (int g = 0; g < G; ++g)
                if (action[g][j] == r) to_root[j].push_back(g);
        }
        rows[0] = r;
        ++count[1];
        span[1][1] = addition[r][0];
        span[1][2] = addition[r][span[1][1]];
        search(1, r + 1, 3);
        std::fprintf(stderr, "%d", r);
        for (int d = 1; d <= 5; ++d)
            std::fprintf(stderr, " %llu", static_cast<unsigned long long>(count[d]));
        std::fprintf(stderr, " %llu\n", static_cast<unsigned long long>(passed));
        std::fflush(stdout);
    }
}
} // namespace

int main(int argc, char **argv) {
    read_table(argc > 1 ? argv[1] : "../valid.bin", accepted);
    read_table("val.dat", value);
    read_table("plus.dat", addition);
    read_table("perm.dat", action);
    for (int i = 0; i < K; ++i) {
        if (*std::max_element(value[i].begin(), value[i].end()) > 2 ||
            *std::max_element(addition[i].begin(), addition[i].end()) >= 243)
            return 1;
    }
    prepare_slices();
    enumerate();
    return std::ferror(stdout) || std::fflush(stdout) != 0;
}
