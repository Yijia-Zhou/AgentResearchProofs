// External witness preflight for the cleared-denominator StrictFast.check.
// prepare_strict_run.py extracts review_kernel.hpp from the identified input ZIP.
#include "review_kernel.hpp"

using Wide = __int128;
I visited = 0, countStrict = 0, minOffset = -1;
Wide minimum = 0;
std::vector<uint8_t> tree;

std::string decimal(Wide x) {
    if (x < 0) return "-" + decimal(-x);
    std::string s;
    do {
        s += char('0' + x % 10);
        x /= 10;
    } while (x != 0);
    std::reverse(s.begin(), s.end());
    return s;
}

Wide strictNumerator(const Geometry& box) {
    I energy = 0, sumWeights = 0;
    V gradient{};
    for (int k = 0; k < 8; ++k)
        if (mag(box.m[k]) > J || box.h[k] < 0)
            throw std::runtime_error("bad midpoint or width");
    for (int i = 0; i < 30; ++i) {
        const Row& row = rows[i];
        C a = amplitude(row, box);
        I s = (sq(a.r) + sq(a.i)) / T;
        I index = std::min(K, std::max<I>(1, up((s + 14) * 8 * K, box.N)));
        I w = weights[index-1];
        if (w < 0) throw std::runtime_error("negative weight");
        sumWeights += w;
        energy += w * (s-14);
        for (int j = 0; j < 8; ++j) {
            C p = row.v[j+1];
            gradient[j] += w * ((p.r*a.r + p.i*a.i) / A);
        }
    }
    Wide error = Wide(J) * (4*sumWeights + L), penalty = 0;
    for (int j = 0; j < 8; ++j) {
        Wide g = Wide(J)*gradient[j] - Wide(threshold)*box.m[j]*L;
        penalty += ((g < 0 ? -g : g) + error)*box.h[j];
    }
    return 6 * (Wide(J)*J*energy - Wide(threshold)*box.N*L - 2*penalty -
                Wide(13)*L*T*box.hh) - Wide(L)*T*J*ceil_sqrt(box.hh);
}

void visit(Box box, int depth) {
    if (depth > 60) throw std::runtime_error("invalid depth");
    I offset = visited;
    int axis = 0;
    if (depth < 8) {
        for (int j=1; j<8; ++j)
            if (box.high[j]-box.low[j] > box.high[axis]-box.low[axis]) axis=j;
    } else {
        axis = tree.at(visited++);
        if (axis == 8) {
            Wide value = strictNumerator(Geometry(box));
            if (minOffset < 0 || value < minimum) { minimum = value; minOffset = offset; }
            if (value <= 0) throw std::runtime_error("strict rejection at " + std::to_string(offset));
            ++countStrict;
            return;
        }
        if (axis == 9 || axis == 10) return;
        if (axis > 7) throw std::runtime_error("bad tag");
    }
    I width = box.high[axis] - box.low[axis];
    if (width <= 0 || width % 4 != 0) throw std::runtime_error("bad split");
    Box right = box;
    right.low[axis] = box.high[axis] = box.low[axis] + width/2;
    visit(box, depth+1);
    visit(right, depth+1);
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    try {
        std::ifstream f(argv[1], std::ios::binary);
        f.read(reinterpret_cast<char*>(&threshold), sizeof(threshold));
        f.read(reinterpret_cast<char*>(rows), 30*sizeof(Row));
        f.read(reinterpret_cast<char*>(weights), sizeof(weights));
        if (!f || f.peek()!=EOF || threshold!=238453079) return 3;
        std::ifstream g(argv[2],std::ios::binary);
        tree.assign(std::istreambuf_iterator<char>(g),{});
        visit(root,0);
        if (visited != 13169004 || countStrict != 5387228 || visited != I(tree.size())) return 4;
        std::cout << "{\"records\":" << visited << ",\"strict_leaves\":" << countStrict
                  << ",\"min_offset\":" << minOffset << ",\"min_numerator\":\"" << decimal(minimum)
                  << "\",\"denominator\":\"" << decimal(Wide(6)*J*J*L*T) << "\"}\n";
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
