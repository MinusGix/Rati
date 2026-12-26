// Finite proofs in docs/PARITY_THRESHOLD.md and docs/PARITY_PINNING.md.
// g++ -std=c++20 -O3 -fopenmp examples/parity_threshold.cpp -o /tmp/parity_threshold
// OMP_NUM_THREADS=8 /tmp/parity_threshold
// OMP_NUM_THREADS=8 /tmp/parity_threshold --pinning
// OMP_NUM_THREADS=8 /tmp/parity_threshold --middle
// OpenMP is optional. All arithmetic is integer, including branch selection.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iterator>
#include <string_view>
#include <vector>

namespace {
using std::array;
using std::max;
using std::min;
using Integer = std::int64_t;
using Wide = __int128_t;
constexpr int bits = 50;
static_assert(40 <= bits && bits <= 50);
constexpr Integer scale = Integer{1} << bits;

void check(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr, "FAILED: %s\n", message);
        std::abort();
    }
}

// Enclose reals in [lo, hi] / scale. Endpoints are at most 2^60 in
// magnitude, so products fit in Wide. C++20 signed >> rounds down.
Wide down(Wide x) {
    return x >> bits;
}
Wide up(Wide x) {
    return -down(-x);
}
struct Interval {
    Integer lo, hi;
    Interval() : lo(0), hi(0) {}
    Interval(Wide a, Wide b) {
        constexpr Wide cap = Wide{1} << 60;
        check(-cap <= a && a <= b && b <= cap, "interval overflow");
        lo = static_cast<Integer>(a);
        hi = static_cast<Integer>(b);
    }
};
Interval operator+(Interval a, Interval b) {
    return {a.lo + b.lo, a.hi + b.hi};
}
Interval operator-(Interval a, Interval b) {
    return {a.lo - b.hi, a.hi - b.lo};
}
Interval operator*(Interval a, Interval b) {
    Wide ac = Wide(a.lo) * b.lo, bd = Wide(a.hi) * b.hi;
    Wide ad = Wide(a.lo) * b.hi, bc = Wide(a.hi) * b.lo;
    return {down(min({ac, ad, bc, bd})), up(max({ac, ad, bc, bd}))};
}
Interval ratio(Integer a, Integer b) {
    check(0 <= a && 0 < b, "invalid fraction");
    Wide x = Wide(a) * scale;
    return {x / b, (x + b - 1) / b};
}
const Interval one{scale, scale}, half{scale / 2, scale / 2};
const Interval log_unit_error{0, 1};

// For 1 <= x <= 2 put z = (x-1)/(x+1). Use the first sixteen
// terms of 2 atanh(z). The tail is at most 2 z^33 / (1-z^2),
// hence at most 9 / (4 * 3^33) < 2^-50. Round outwards throughout.
Interval normalized_log(Integer x) {
    check(scale <= x && x <= 2 * scale, "log normalization");
    Interval z = ratio(x - scale, x + scale);
    Interval zz = z * z, sum;
    static const auto coeff = [] {
        array<Interval, 16> c;
        for (int i = 0; i < 16; ++i) c[i] = ratio(2, 2 * i + 1);
        return c;
    }();
    for (int i = 15; i >= 0; --i) sum = coeff[i] + zz * sum;
    return z * sum + log_unit_error;
}
const Interval log_two = normalized_log(2 * scale);
Interval point_log(Integer x) {
    check(0 < x && x <= scale, "log domain");
    struct Entry { Integer key; Interval value; };
    static thread_local Entry memo[16384];
    auto& slot = memo[(static_cast<std::uint64_t>(x) * 0x9e3779b97f4a7c15ULL) >> 50];
    if (slot.key != x) {
        int n = bits + 1 - std::bit_width(static_cast<std::uint64_t>(x));
        slot.value = normalized_log(x << n) - Interval(n * log_two.lo, n * log_two.hi);
        slot.key = x;
    }
    return slot.value;
}
Interval ln(Interval x) {
    return {point_log(x.lo).lo, point_log(x.hi).hi};
}

// Input is a probability. Intersect with [0,1], including structural zeros.
Interval F(Interval x) {
    x = {max(Integer{0}, x.lo), min(scale, x.hi)};
    if (x.hi == 0) return {};
    if (x.lo == 0) {
        // -x log x increases up to 1/e.
        if (x.hi > scale / 4) return {0, scale};
        return {0, up(-Wide(x.hi) * point_log(x.hi).lo)};
    }
    return Interval{} - x * ln(x);
}
Interval h(Interval x) {
    return F(x) + F(one - x);
}

// Root bounds from ParityIntersection.lean. The low side uses Axis.rare.
// Above the crossing enclose() verifies the cap from Pinned.frequent.
const Interval root{ratio(15895568287411, 100000000000000).lo,
                    ratio(15895568287412, 100000000000000).hi};
using Pair = array<Interval, 2>;

// The first two margins subtract an affine upper bound on the proposed
// score. The joint margin adds an affine lower bound on I minus that score
// to A + B - H(S). Store the two endpoint values of each affine function.
struct Band {
    Pair noises, Q, R, prices;
    Pair target{}, base{};
    bool middle = false;
    Pair factor_log[2] = {{log_two + ln(one - noises[0]), log_two + ln(noises[0])},
                          {log_two + ln(one - noises[1]), log_two + ln(noises[1])}};
};

const Interval cap = ratio(356, 1000);

Band threshold() {
    Band b{{ratio(11, 100), root},
           {ratio(120, 1000), ratio(133, 1000)},
           {ratio(141, 1000), ratio(154, 1000)},
           {ratio(12, 100), ratio(15, 100)}};
    const Interval slope = ln(one - root) - ln(root);
    b.target = {half * (h(root) + (b.noises[0] - root) * slope), half * h(root)};
    for (int i : {0, 1}) b.base[i] = log_two - b.target[i] - b.target[i] - b.target[i];
    return b;
}

using Weights = array<Interval, 4>;
using Labels = array<int, 16>; // row major. -1 is an as-yet unassigned rare cell.
using Bits = array<int, 4>;

// The distinguished parity on each axis is ordered as unmarked, marked,
// then the opposite parity, then a spare atom of either parity.
struct Spare {
    int role;
    bool copy;
};
template <class Entry> Spare classify(Entry entry, bool opposite) {
    int role = opposite ? 2 : (entry(3, 0) != 0 && entry(3, 2) != 0 ? 1 : 0);
    bool copy = true;
    for (int j = 0; j < 3; ++j)
        if (entry(3, j) != entry(role, j)) copy = false;
    return {role, copy};
}

// Local check. At an extreme relative weight a spare is absent or
// takes 60% of its role for copies and either 5% or 10% otherwise.
// The global containment test uses the identical share.
int denominator(const Band& band, Spare extra) {
    return band.middle && extra.role != 1 ? 20 : 10;
}
Weights split(const Band& band, Interval q, Spare extra, bool present) {
    Weights x{one - q, q, one, {}};
    if (present) {
        x[3] = x[extra.role] * (extra.copy ? ratio(6, 10) : ratio(1, denominator(band, extra)));
        x[extra.role] = x[extra.role] - x[3];
    }
    return x;
}

// Evaluate the full partition directly, with no relaxation of the joint cost.
struct Margins {
    Interval left, right, joint;
};
Margins local_corner(const Band& band, const Labels& label, const Bits& b, const Bits& c, int end,
                     const Weights& x, const Weights& y) {
    // Three existing labels, at most seven new ones.
    Interval rows[4][10], cols[4][10], mass[10], a, d, entropy;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            int g = label[4 * i + j];
            Interval f = b[i] == c[j] ? one - band.noises[end] : band.noises[end];
            rows[i][g] = rows[i][g] + f * y[j];
            cols[j][g] = cols[j][g] + f * x[i];
            mass[g] = mass[g] + half * x[i] * f * y[j];
        }
    for (int g = 0; g < 10; ++g) {
        entropy = entropy + F(mass[g]);
        for (int i = 0; i < 4; ++i) {
            a = a + half * x[i] * F(rows[i][g]);
            d = d + half * y[i] * F(cols[i][g]);
        }
    }
    return {a - band.target[end], d - band.target[end], band.base[end] + a + d - entropy};
}

void check_prices(const Band& band, const Margins& m) {
    for (Interval alpha : band.prices)
        for (Interval beta : band.prices)
            check((m.joint + alpha * m.left + beta * m.right).lo > 0, "local priority bound");
}

// At the exact tie even outward rounding would spoil equality. Split the
// rectangle at the two crossing biases. In each quadrant use one fixed
// pair of prices and check the three other corners at the upper endpoint.
void check_ideal(const Band& band) {
    const Interval q_star{ratio(126736992994734, 1000000000000000).lo,
                          ratio(126736992994741, 1000000000000000).hi};
    const Interval r_star{ratio(147185985744091, 1000000000000000).lo,
                          ratio(147185985744101, 1000000000000000).hi};
    const Labels f{0, 2, 0, 0, 1, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0};
    const Bits parity{0, 0, 1, 1};
    auto ideal = [&](int e, Interval q, Interval r) {
        return local_corner(band, f, parity, parity, e, Weights{one - q, q, one, {}},
                            Weights{one - r, r, one, {}});
    };
    for (int i : {0, 1})
        for (int j : {0, 1}) {
            check_prices(band, ideal(0, band.Q[i], band.R[j]));
            for (auto m : {ideal(1, band.Q[i], band.R[j]), ideal(1, q_star, band.R[j]),
                           ideal(1, band.Q[i], r_star)})
                check((m.joint + band.prices[j] * m.left + band.prices[i] * m.right).lo > 0,
                      "priority quadrant");
        }
    std::puts("Ideal priority corners certified.");
}

void check_local(const Band& band) {
    for (int left : {0, 1})
        for (int right : {0, 1}) {
            Bits b{0, 0, 1, left}, c{0, 0, 1, right};
            Labels label{0, 2, 0, -1, 1, 1, 1, -1, 0, 2, 0, -1, -1, -1, -1, -1};
            // Enumerate the partitions of the seven spare cells, up to renaming.
            std::vector<Labels> all;
            auto enumerate = [&](auto&& next, int pos, int fresh) -> void {
                if (pos == 16) {
                    all.push_back(label);
                } else if (label[pos] >= 0) {
                    next(next, pos + 1, fresh);
                } else {
                    for (int g = 0; g <= fresh; ++g) {
                        label[pos] = g;
                        next(next, pos + 1, fresh + (g == fresh));
                    }
                    label[pos] = -1;
                }
            };
            enumerate(enumerate, 0, 3);
            check(all.size() == 60814, "spare partition count");
            int tested = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : tested)
#endif
            for (int n = 0; n < int(all.size()); ++n) {
                const auto& f = all[n];
                auto x = classify([&](int i, int j) { return f[4 * i + j]; }, left);
                auto y = classify([&](int i, int j) { return f[4 * j + i]; }, right);
                for (bool u : {false, true})
                    for (bool v : {false, true}) {
                        // Exact copies on positive support are covered by the ideal case.
                        // When both spares are present, check their intersection too.
                        if ((!u || x.copy) && (!v || y.copy) &&
                            (!u || !v || f[15] == f[4 * x.role + y.role]))
                            continue;
                        for (int e : {0, 1})
                            for (Interval q : band.Q)
                                for (Interval r : band.R)
                                    check_prices(band,
                                                 local_corner(band, f, b, c, e, split(band, q, x, u),
                                                              split(band, r, y, v)));
                        ++tested;
                    }
            }
            std::printf("spare parities %d%d: %zu partitions, %d nonideal splits\n", left, right,
                        all.size(), tested);
        }
}

// Global check. On either axis the four weights sum to one PER parity.
// This gives a square (2+2) or a triangle (3+1) after sorting.
struct Subsets {
    Interval prob[16], price[16], entropy[16], complement[16];
};
struct Vertex {
    Weights weight;
    Subsets lookup[2][2];
    Vertex(const Band& band, const Bits& parity, Weights w) : weight(w) {
        // Conditional on a bit on the other side. price is the integral
        // of log(P_ij / (P_i P_j)) over the subset in this conditional law.
        for (int end : {0, 1})
            for (int bit : {0, 1}) {
                auto& table = lookup[end][bit];
                for (int mask = 1; mask < 16; ++mask) {
                    int i = std::countr_zero(unsigned(mask)), rest = mask & (mask - 1);
                    int flip = parity[i] != bit;
                    Interval rate = w[i] * (flip ? band.noises[end] : one - band.noises[end]);
                    Interval p = table.prob[rest] + rate;
                    table.prob[mask] = p;
                    table.price[mask] = table.price[rest] + rate * band.factor_log[end][flip];
                    table.entropy[mask] = F(p);
                    table.complement[mask] = F(one - p);
                }
            }
    }
};
using Triangle = array<const Vertex*, 3>;
struct Axis {
    Bits bit;
    std::vector<Vertex> points;
    Axis(const Band& band, Bits parity) : bit(parity) {
        Interval third = ratio(1, 3);
        if (bit[1] != bit[2]) {
            points.emplace_back(band, bit, Weights{one, {}, one, {}});
            points.emplace_back(band, bit, Weights{one, {}, half, half});
            points.emplace_back(band, bit, Weights{half, half, one, {}});
            points.emplace_back(band, bit, Weights{half, half, half, half});
        } else {
            points.emplace_back(band, bit, Weights{one, {}, {}, one});
            points.emplace_back(band, bit, Weights{half, half, {}, one});
            points.emplace_back(band, bit, Weights{third, third, third, one});
        }
    }
    std::vector<Triangle> triangles() const {
        Triangle first{&points[0], &points[1], &points[2]};
        if (points.size() == 3) return {first};
        return {first, {&points[3], &points[1], &points[2]}};
    }
};

// A partial partition. Zero is the common label. Nonzero labels are
// identified in order of first assignment. Each slice is a four-bit subset.
struct Slice {
    int rare = 0, wild = 0;
    int assigned[17] = {};
};
struct Pattern {
    Labels f;
    int count;
    Slice rows[4], cols[4];
    Pattern(Labels label, int n) : f(label), count(n) {
        auto include = [](Slice& s, int j, int g) {
            if (g != 0) s.rare |= 1 << j;
            if (g < 0) s.wild |= 1 << j;
            if (g > 0) s.assigned[g] |= 1 << j;
        };
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                include(rows[i], j, f[4 * i + j]);
                include(cols[j], i, f[4 * i + j]);
            }
    }
};

struct Assignment {
    Integer row[4] = {}, col[4] = {};
    Integer upper = 0;
};
struct Bound {
    Integer a, b, c, t; // lower endpoints of the four adjusted costs
    Integer largest() const { return max({a, b, c, t}); }
    Wide dot(Bound w) const {
        return Wide(a) * w.a + Wide(b) * w.b + Wide(c) * w.c + Wide(t) * w.t;
    }
};

Bound corner(const Band& band, const Bits& b, const Bits& c, const Vertex& x, const Vertex& y,
             const Pattern& m, int end) {
    Interval rare, wild, common = band.base[end];
    Integer a = -band.target[end].hi, d = -band.target[end].hi;
    Assignment groups[17];
    auto slice = [&](const Slice& s, const Subsets& table, Interval weight, int i, bool row) {
        if (row) {
            rare = rare + weight * table.prob[s.rare];
            wild = wild + weight * table.prob[s.wild];
            common = common - weight * table.price[s.rare];
        }
        Interval zero = table.complement[s.rare];
        common = common + weight * zero;
        // A concave function on the simplex is bounded below by its
        // smallest vertex value. Put ALL wild mass on one label.
        Interval fixed = zero;
        Integer delta = table.entropy[s.wild].lo;
        for (int g = 1; g <= m.count; ++g) {
            int part = s.assigned[g];
            if (part == 0) continue;
            fixed = fixed + table.entropy[part];
            delta = min(delta, (table.entropy[part | s.wild] - table.entropy[part]).lo);
            auto& u = groups[g];
            Interval mass = weight * table.prob[part];
            if (row) {
                u.row[i] = mass.lo;
                u.upper += mass.hi;
            } else {
                u.col[i] = mass.lo;
            }
        }
        return (weight * (fixed + Interval(delta, delta))).lo;
    };
    for (int i = 0; i < 4; ++i) {
        a += slice(m.rows[i], y.lookup[end][b[i]], half * x.weight[i], i, true);
        d += slice(m.cols[i], x.lookup[end][c[i]], half * y.weight[i], i, false);
    }
    Integer joint = (common - F(one - rare)).lo;
    // KL against the product of the conditional marginals is at least
    // the product mass of forbidden cells. Use lower bounds on the two
    // assigned marginals and an upper bound on the final group mass.
    for (int g = 1; g <= m.count; ++g) {
        const auto& u = groups[g];
        Wide holes = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                if (m.f[4 * i + j] >= 0 && m.f[4 * i + j] != g) holes += Wide(u.row[i]) * u.col[j];
        if (u.upper > 0) {
            Wide lower = holes / (u.upper + wild.hi);
            check(0 <= lower && lower <= scale, "forbidden mass");
            joint += static_cast<Integer>(lower);
        }
    }
    return {a, d, joint, (rare - cap).lo};
}

// A sufficient test for containment in the domain of the local proof.
// All constraints here are linear in the weights. Check every vertex.
using Order = array<int, 4>;
bool fits(const Band& band, Triangle axis, Order order, Spare spare, const Pair& range) {
    for (auto v : axis) {
        Interval extra = v->weight[order[3]], main = v->weight[order[spare.role]];
        Interval q = v->weight[order[1]];
        if (spare.role == 1) q = q + extra;
        if (q.lo < range[0].hi || q.hi > range[1].lo) return false;
        if (spare.copy ? 2 * extra.hi > 3 * main.lo
                       : (denominator(band, spare) - 1) * extra.hi > main.lo)
            return false;
    }
    return true;
}

bool local(const Band& band, const Bits& b, const Bits& c, Triangle x, Triangle y, const Labels& f,
           bool reversed) {
    // Try all placements of the main 3 by 3 pattern that respect parity.
    Order u{0, 1, 2, 3};
    do {
        int bit = b[u[0]];
        if (b[u[1]] != bit || b[u[2]] == bit) continue;
        Order v{0, 1, 2, 3};
        do {
            if (c[v[0]] != bit || c[v[1]] != bit || c[v[2]] == bit) continue;
            auto entry = [&](int i, int j) {
                return f[reversed ? 4 * v[j] + u[i] : 4 * u[i] + v[j]];
            };
            int l = entry(1, 0), r = entry(0, 1);
            if (l <= 0 || r <= 0 || l == r || entry(1, 1) != l || entry(1, 2) != l ||
                entry(2, 1) != r || entry(0, 0) || entry(0, 2) || entry(2, 0) || entry(2, 2))
                continue;
            // Unknown cells are necessarily nonzero. They may determine a
            // role, but cannot certify that a spare is an exact copy.
            auto reverse = [&](int i, int j) { return entry(j, i); };
            if (fits(band, x, u, classify(entry, b[u[3]] != bit), band.Q) &&
                fits(band, y, v, classify(reverse, c[v[3]] != bit), band.R))
                return true;
        } while (std::next_permutation(v.begin(), v.end()));
    } while (std::next_permutation(u.begin(), u.end()));
    return false;
}

// Any fixed nonnegative weights work, provided the same ones give a
// strictly positive result at all 18 corners. Strict separation is
// needed to classify ties as well. The list affects search time only.
bool separated(const Band& band, const array<Bound, 18>& values) {
    constexpr Bound tests[] = {{1, 0, 0, 0},
                               {0, 1, 0, 0},
                               {0, 0, 1, 0},
                               {0, 0, 0, 1},
                               {13681, 13336, 100000, 0},
                               {13336, 13681, 100000, 0},
                               {1, 1, 0, 0},
                               {1, 1, 10, 0},
                               {3, 0, 20, 0},
                               {0, 3, 20, 0},
                               {7, 7, 100, 0},
                               {1, 1, 2, 0},
                               {1, 1, 1, 0},
                               {1, 2, 0, 0},
                               {2, 1, 0, 0},
                               {1, 1, 10, 10},
                               {1, 1, 0, 1},
                               {0, 0, 1, 1}};
    for (auto w : tests)
        if (std::all_of(values.begin(), values.end(), [&](Bound v) { return v.dot(w) > 0; }))
            return true;
    if (band.middle) {
        // In the middle bands the useful singleton prices are much smaller.
        for (Integer a : {band.prices[0].lo, band.prices[1].hi, Integer(0)})
            for (Integer b : {band.prices[0].lo, band.prices[1].hi, Integer(0)}) {
                const Bound w{a, b, scale, 0};
                if (std::all_of(values.begin(), values.end(), [&](Bound v) { return v.dot(w) > 0; }))
                    return true;
            }
    }
    return false;
}

// Completions of r wild cells with k distinct rare labels already present.
// These counts depend only on k and r, independently of the search order.
constexpr auto ways = [] {
    array<array<Integer, 17>, 17> a{};
    for (int k = 0; k <= 16; ++k) a[k][0] = 1;
    for (int r = 1; r <= 16; ++r)
        for (int k = 0; k + r <= 16; ++k) a[k][r] = k * a[k][r - 1] + a[k + 1][r - 1];
    return a;
}();
static_assert(ways[3][7] == 60814 && ways[0][16] == 10480142147);
constexpr int max_depth = 64;

// Heuristic only. Pick either an edge to bisect or a wildcard to label.
// Every child must be checked, independently of these scores.
struct Choice {
    int cell = -1, side = -1, start = -1, stop = -1;
};
Integer estimate(const Vertex* v, int i) {
    return v->weight[i].hi;
}
// Round a square root down to a power of two, in the same units.
Integer importance(Integer w) {
    if (w == 0) return 0;
    int power = std::bit_width(static_cast<std::uint64_t>(w)) - 1;
    return Integer{1} << ((bits + power) / 2);
}
Choice choose(const Bits& b, const Bits& c, Triangle x, Triangle y, const Labels& f, int hit,
              int depth) {
    Choice result;
    Wide best = -1;
    for (int side : {0, 1}) {
        const auto& s = side ? c : b;
        const auto& t = side ? b : c;
        auto u = side ? y : x, v = side ? x : y;
        auto color = [&](int i, int j) { return f[side ? 4 * j + i : 4 * i + j]; };
        Integer span[4] = {};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                bool unique = true;
                for (int k = 0; k < 4; ++k)
                    if (i != k && s[i] == s[k] && color(i, j) == color(k, j)) unique = false;
                if (unique) {
                    Integer w = max({estimate(v[0], j), estimate(v[1], j), estimate(v[2], j)});
                    span[i] += (s[i] == t[j] ? 100 : 35) * importance(w) / 100;
                }
            }
        for (int i = 0; i < 3; ++i)
            for (int j = i + 1; j < 3; ++j) {
                Wide width = 0;
                for (int k = 0; k < 4; ++k)
                    width += Wide(span[k]) * std::abs(estimate(u[i], k) - estimate(u[j], k));
                if (width > best) {
                    best = width;
                    result = {-1, side, i, j};
                }
            }
    }
    Wide top = -1;
    int cell = -1;
    for (int k = 0; k < 16; ++k)
        if (f[k] < 0) {
            int i = k / 4, j = k % 4;
            Wide score = 0;
            for (int u = 0; u < 3; ++u)
                for (int v = 0; v < 3; ++v) {
                    Wide mass = Wide(estimate(x[u], i)) * estimate(y[v], j) *
                                (b[i] == c[j] ? 841 : 159) / 1000;
                    if (hit < 0)
                        score += mass / 9;
                    else if (hit / 6 == u && (hit / 2) % 3 == v)
                        score += mass;
                }
            if (score > top) {
                top = score;
                cell = k;
            }
        }
    if (cell >= 0 && ((hit >= 0 && 20 * top > best) || (depth > 5 && 10 * top > 3 * best) ||
                      best == 0 || depth >= max_depth))
        result.cell = cell;
    return result;
}

struct Search {
    const Band& band;
    const Bits& b;
    const Bits& c;
    long long nodes = 0, near = 0;
    // Sum the covered volume for each partition. Bisections halve the
    // volume. Label branches divide the set of partitions. Scale by 2^64
    // to keep this exact, using at most 64 + 34 bits per root.
    Wide covered = 0;
    void solve(Triangle x, Triangle y, const Labels& f, int count, int depth) {
        ++nodes;
        Pattern pattern(f, count);
        array<Bound, 18> values;
        int hit = -1;
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int e : {0, 1}) {
                    int k = 6 * i + 2 * j + e;
                    values[k] = corner(band, b, c, *x[i], *y[j], pattern, e);
                    if (values[k].largest() < 0) hit = k;
                }
        bool done = hit < 0 && separated(band, values);
        if (!done && count >= 2 &&
            (local(band, b, c, x, y, f, false) || local(band, c, b, y, x, f, true))) {
            ++near;
            done = true;
        }
        if (done) {
            auto wild = std::count(f.begin(), f.end(), -1);
            check(count + wild <= 16, "partition count");
            covered += Wide(ways[count][wild]) << (max_depth - depth);
            return;
        }

        auto move = choose(b, c, x, y, f, hit, depth);
        if (move.cell >= 0) {
            // Choose each existing rare label, then one fresh label.
            check(f[move.cell] < 0 && count < 16, "label branch");
            Labels child = f;
            for (int g = 1; g <= count + 1; ++g) {
                child[move.cell] = g;
                solve(x, y, child, max(count, g), depth);
            }
        } else {
            check(depth < max_depth && move.side >= 0 && move.start < move.stop,
                  "unresolved region");
            auto& side = move.side ? y : x;
            auto u = side[move.start], v = side[move.stop];
            Weights mid;
            for (int i = 0; i < 4; ++i) mid[i] = half * (u->weight[i] + v->weight[i]);
            Vertex middle(band, move.side ? c : b, mid);
            side[move.start] = &middle;
            solve(x, y, f, count, depth + 1);
            side[move.start] = u;
            side[move.stop] = &middle;
            solve(x, y, f, count, depth + 1);
        }
    }
};

void check_global(const Band& band, Bits rows, Bits cols) {
    Axis left(band, rows), right(band, cols);
    auto xs = left.triangles(), ys = right.triangles();
    long long nodes = 0, near = 0, partitions = 0;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 32) reduction(+ : nodes, near, partitions)
#endif
    for (int mask = 1; mask < 65536; ++mask) {
        Labels label;
        for (int k = 0; k < 16; ++k) label[k] = (mask & (1 << k)) ? -1 : 0;
        Search s{band, rows, cols};
        auto expected = ways[0][std::popcount(unsigned(mask))];
        partitions += expected;
        for (auto x : xs)
            for (auto y : ys) {
                s.covered = 0;
                s.solve(x, y, label, 0, 0);
                check(s.covered == (Wide(expected) << max_depth), "incomplete search");
            }
        nodes += s.nodes;
        near += s.near;
    }
    // Add one distinguished cell of color 0. The empty rare subset
    // accounts for the single excluded partition of these 17 cells.
    check(partitions == 82864869804LL - 1, "Bell(17) count");
    std::printf("shapes %d+%d by %d+%d%s: 65535 subsets, %lld nodes, %lld local\n", 3 - rows[2],
                1 + rows[2], 3 - (cols[2] ^ cols[0]), 1 + (cols[2] ^ cols[0]),
                cols[0] ? " opposite" : "", nodes, near);
}

void check_tables(const Band& band) {
    check_local(band);
    // Up to exchanging the axes and flipping both bits simultaneously.
    const Bits square{0, 0, 1, 1}, triangle{0, 0, 0, 1}, opposite{1, 1, 1, 0};
    check_global(band, square, square);
    check_global(band, square, triangle);
    check_global(band, triangle, triangle);
    check_global(band, triangle, opposite);
}

// Above the crossing the ideal minimizer moves continuously with p.
// A trial pair encloses the true score between the least and the
// greatest of its three costs (Pinned.sandwich). These polynomial
// guesses merely keep the enclosures narrow. No fit error is assumed.
Interval left_cost(Interval p, Interval q, Interval r) {
    return half * (h(p * r) + (one - q) * h((one - p) * r));
}
// Trial marks and prices near the moving solution on [1/5, 3/10].
// Coefficients in trillionths, rounded from degree-eight fits in
// 20*p - 5. No accuracy or monotonicity assumption about these fits is
// used. The checks below justify the chosen boxes and margins.
Interval propose(Interval p, int index) {
    static constexpr Integer coeff[4][9] = {
        {-57769, 290651, -1200999, 3784118, 4833648, -349881039, 5038430521,
         -28797489039, 55576415234},
        {65740, -445797, 2852308, -19417745, 128801937, -902152401, 6808463721,
         -32230293650, 58529790334},
        {1249032, -5546984, 21785613, -96411837, 424553155, -1844422185, 8039129317,
         -27065608595, 41776076426},
        {883535, -4137619, 17380973, -81276406, 377171514, -1721109682, 7795776046,
         -26752519690, 41584008583}};
    const Interval v = ratio(20, 1) * p - ratio(5, 1);
    Interval z;
    for (auto a : coeff[index]) {
        Interval c = ratio(std::abs(a), 1000000000000);
        z = v * z + (a < 0 ? Interval{} - c : c);
    }
    return z;
}
Interval trial(Interval p, bool middle) {
    Interval u = ratio(18, 100) - p;
    Interval q = ratio(10671348, 100000000) +
                 u * (ratio(897669, 1000000) +
                      u * (ratio(2538, 1000) + u * (ratio(13, 10) - u * ratio(18, 1))));
    Interval r = ratio(12009875, 100000000) +
                 u * (ratio(1170129, 1000000) +
                      u * (ratio(515, 100) + u * (ratio(181, 10) + u * ratio(68, 1))));
    if (middle) {
        q = propose(p, 0);
        r = propose(p, 1);
    }
    check(q.lo > 0 && q.hi < scale && r.lo > 0 && r.hi < scale, "trial probabilities");
    Interval a = left_cost(p, q, r), b = left_cost(p, {}, q);
    Interval s = half * q, v = half * r * (one - (one - p) * q);
    Interval j = log_two - h(p) + a + b - (F(s) + F(v) + F(one - s - v));
    return {min({a.lo, b.lo, j.lo}), max({a.hi, b.hi, j.hi})};
}

Interval affine(const Pair& ends, Interval u) {
    return ends[0] + u * (ends[1] - ends[0]);
}
template <int cells> Interval unit_cell(int i) {
    static_assert(scale % cells == 0);
    return {i * (scale / cells), (i + 1) * (scale / cells)};
}

// Adjust two secants until they bound the true score and I minus the
// score on every cell, and enclose the actual biases by the inverse test.
void enclose(Band& band) {
    for (int i : {0, 1}) {
        Interval p = band.noises[i];
        Integer top = trial(p, band.middle).hi;
        band.target[i] = {top, top};
        band.base[i] = log_two - h(p) - band.target[i];
    }
    constexpr int cells = 16384;
    Integer lift = 0, drop = 0;
    for (int i = 0; i < cells; ++i) {
        Interval u = unit_cell<cells>(i), p = affine(band.noises, u), t = trial(p, band.middle);
        lift = max(lift, t.hi - affine(band.target, u).lo);
        drop = max(drop, affine(band.base, u).hi - (log_two - h(p) - t).lo);
        check(left_cost(p, {}, band.Q[0]).hi < t.lo && t.hi < left_cost(p, {}, band.Q[1]).lo &&
                  left_cost(p, band.Q[0], band.R[0]).hi < t.lo &&
                  t.hi < left_cost(p, band.Q[1], band.R[1]).lo,
              "moving mark enclosure");
    }
    for (int i : {0, 1}) {
        band.target[i] = band.target[i] + Interval(lift, lift);
        band.base[i] = band.base[i] - Interval(drop, drop);
        check(2 * band.target[i].hi < -ln(one - cap).hi, "common label");
        check(band.base[i].lo > 0, "constant label");
    }
}

// At the true biases all three margins vanish. For each quadrant
// choose alpha according to the r side and beta according to the q side.
// Separate concavity means we only need signs at the outer endpoints.
Interval D(Interval x) {
    return ln(one - x) - ln(x);
}
void check_moving(const Band& band) {
    constexpr int cells = 128;
    for (int i = 0; i < cells; ++i) {
        Interval p = affine(band.noises, unit_cell<cells>(i)), d = one - p;
        for (int k = 0; k < cells; ++k) {
            Interval u = unit_cell<cells>(k);
            for (int side : {0, 1}) {
                auto outward = [&](Interval x) { return side ? x.lo > 0 : x.hi < 0; };
                // Twice the q derivative at the outer q edge.
                Interval q = band.Q[side], r = affine(band.R, u);
                Interval s = half * q, v = half * r * (one - d * q), z = one - s - v;
                Interval slope = (one + band.prices[side]) * (p * D(p * q) + d * D(d * q)) -
                                 (ln(z) - ln(s) - d * r * (ln(z) - ln(v)));
                for (Interval alpha : band.prices)
                    check(outward(slope - (one + alpha) * h(d * r)), "moving q derivative");
                // Twice the r derivative at the outer r edge.
                q = affine(band.Q, u);
                r = band.R[side];
                v = half * r * (one - d * q);
                z = one - half * q - v;
                check(
                    outward((one + band.prices[side]) * (p * D(p * r) + (one - q) * d * D(d * r)) -
                            (one - d * q) * (ln(z) - ln(v))),
                    "moving r derivative");
            }
        }
    }
    std::puts("Moving priority minimum and affine bounds certified.");
}

void pinning() {
    // In thousandths. Use the exact crossing as the first lower endpoint.
    struct Step {
        int end, q0, q1, r0, r1, low, high;
    };
    constexpr Step steps[] = {
        {165, 116, 131, 135, 151, 117, 142}, {170, 112, 125, 128, 143, 110, 131},
        {175, 107, 120, 122, 137, 103, 122}, {180, 103, 115, 116, 130, 97, 114},
        {185, 99, 110, 111, 124, 91, 107},   {190, 94, 106, 105, 118, 85, 100},
        {195, 90, 101, 100, 112, 80, 94},    {200, 86, 97, 95, 107, 75, 88}};
    static_assert(steps[std::size(steps) - 1].end == 200);
    auto pair = [](int a, int b) {
        check(0 < a && a < b && b < 1000, "invalid band");
        return Pair{ratio(a, 1000), ratio(b, 1000)};
    };
    Interval start = root;
    for (auto [end, q0, q1, r0, r1, low, high] : steps) {
        Interval stop = ratio(end, 1000);
        check(start.hi < stop.lo && stop.hi < half.lo, "noise range");
        std::printf("Pinning through p = %d/1000\n", end);
        Band band{{start, stop}, pair(q0, q1), pair(r0, r1), pair(low, high)};
        enclose(band);
        check_moving(band);
        check_tables(band);
        start = stop;
    }
}

// Continue pinning from exactly one fifth to three tenths. Narrower
// noise bands keep the affine relaxation below the local margins.
void middle() {
    constexpr int start = 2000, stop = 3000;
    int p = start;
    while (p < stop) {
        const int width = p < 2400 ? 50 : p < 2600 ? 40 : p < 2800 ? 25 : 20;
        int next = p + width;
        check(next <= stop, "middle noise coverage");
        Interval a = ratio(p, 10000), b = ratio(next, 10000);
        auto marks = [&](int i) {
            return Pair{propose(b, i) * ratio(978, 1000), propose(a, i) * ratio(1022, 1000)};
        };
        Pair prices{propose(b, 3) * ratio(982, 1000), propose(a, 2) * ratio(1018, 1000)};
        Band band{{a, b}, marks(0), marks(1), prices};
        band.middle = true;
        for (const auto& pair : {band.noises, band.Q, band.R, band.prices})
            check(0 < pair[0].lo && pair[0].hi < pair[1].lo && pair[1].hi < scale, "middle box");
        std::printf("Pinning from p = %d/10000 through %d/10000\n", p, next);
        enclose(band);
        check_moving(band);
        check_tables(band);
        p = next;
    }
    check(p == stop, "middle endpoint");
}
} // namespace

int main(int argc, char** argv) {
    if (argc == 1) {
        const Band band = threshold();
        check_ideal(band);
        check_tables(band);
    } else if (argc == 2 && std::string_view(argv[1]) == "--pinning") {
        pinning();
    } else if (argc == 2 && std::string_view(argv[1]) == "--middle") {
        middle();
    } else {
        std::fputs("Usage: parity_threshold [--pinning|--middle]\n", stderr);
        return 2;
    }
    std::puts("All regions certified.");
}
