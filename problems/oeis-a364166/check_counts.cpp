// Exact counts of unordered odd-prime partitions of 2*k, using blocked NTT.
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint32_t;
using Vector = std::vector<Word>;
constexpr Word modulus = 2013265921;
constexpr Word generator = 31;
constexpr Word previous_limit = 67108862;

Word multiply(Word a, Word b) { return std::uint64_t(a) * b % modulus; }
Word add(Word a, Word b) { return a + b >= modulus ? a + b - modulus : a + b; }
Word subtract(Word a, Word b) { return a >= b ? a - b : a + modulus - b; }

Word power(Word base, Word exponent) {
    Word result = 1;
    for (; exponent; exponent /= 2, base = multiply(base, base)) {
        if (exponent & 1) result = multiply(result, base);
    }
    return result;
}

class Transform {
    int length;
    Vector roots;
public:
    explicit Transform(int n) : length(n), roots(n) {
        for (int half = 1; half < n; half *= 2) {
            Word root = power(generator, (modulus - 1) / (2 * half));
            roots[half] = 1;
            for (int j = 1; j < half; ++j) roots[half+j] = multiply(roots[half+j-1], root);
        }
    }
    // Decimation in frequency and decimation in time use the same ordering.
    void forward(Vector& a) const {
        for (int half = length / 2; half; half /= 2) {
            for (int start = 0; start < length; start += 2 * half) {
                for (int j = 0; j < half; ++j) {
                    Word x = a[start+j], y = a[start+half+j];
                    a[start+j] = add(x, y);
                    a[start+half+j] = multiply(subtract(x, y), roots[half+j]);
                }
            }
        }
    }
    void inverse(Vector& a) const {
        for (int half = 1; half < length; half *= 2) {
            for (int start = 0; start < length; start += 2 * half) {
                for (int j = 0; j < half; ++j) {
                    Word x = a[start+j], y = a[start+half+j];
                    if (j) y = multiply(y, modulus - roots[2*half-j]);
                    a[start+j] = add(x, y);
                    a[start+half+j] = subtract(x, y);
                }
            }
        }
        Word scale = power(length, modulus - 2);
        for (Word& x : a) x = multiply(x, scale);
    }
};

struct Summary {
    std::uint64_t starts = 0, equal_pairs = 0, equal_triples = 0;
    Word spread = std::numeric_limits<Word>::max(), at = 0, first = 0, second = 0, third = 0;
    void observe(Word k, Word x, Word y, Word z) {
        ++starts;
        equal_pairs += x == y;
        equal_triples += x == y && y == z;
        Word delta = std::max({x, y, z}) - std::min({x, y, z});
        if (delta < spread) {
            spread = delta; at = k; first = x; second = y; third = z;
        }
    }
    void print() const {
        std::cout << starts << ' ' << equal_pairs << ' ' << equal_triples << ' '
                  << spread << ' ' << at << ' ' << first << ' ' << second << ' ' << third;
    }
};

void read_block(const std::string& name, Vector& a) {
    std::ifstream file(name, std::ios::binary);
    if (!file.read(reinterpret_cast<char*>(a.data()), a.size()*sizeof(Word)))
        throw std::runtime_error("Could not read transform " + name);
}
void write_block(const std::string& name, const Vector& a) {
    std::ofstream file(name, std::ios::binary);
    if (!file.write(reinterpret_cast<const char*>(a.data()), a.size()*sizeof(Word)))
        throw std::runtime_error("Could not write transform " + name);
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "Usage: check_counts BLOCK_BITS BLOCK_COUNT SCRATCH_PREFIX\n";
        return 2;
    }
    int bits = std::stoi(argv[1]), blocks = std::stoi(argv[2]);
    std::string prefix = argv[3];
    if (bits < 4 || bits > 24 || blocks < 1 || std::int64_t(1 << bits)*blocks >= modulus/2)
        throw std::invalid_argument("Unsupported block dimensions");
    const int size = 1 << bits, length = 2*size, limit = size*blocks;
    auto path = [&](int i) { return prefix + "-" + std::to_string(i) + ".ntt"; };
    for (int i = 0; i < blocks; ++i) {
        if (std::filesystem::exists(path(i))) throw std::runtime_error("Scratch file already exists");
    }
    std::vector<bool> composite(limit, false);
    composite[0] = true;  // index i represents the odd integer 2*i + 1
    for (int i = 1; std::int64_t(2*i+1)*(2*i+1) < 2LL*limit; ++i) {
        if (composite[i]) continue;
        int p = 2*i+1;
        for (std::int64_t j = std::int64_t(p)*p/2; j < limit; j += p) composite[j] = true;
    }

    Transform ntt(length);
    Vector left(length), right(length), total(length), carry(size);
    std::cout << "N " << limit << " B " << size << " blocks " << blocks << " modulus " << modulus << '\n';
    for (int i = 0; i < blocks; ++i) {
        std::fill(left.begin(), left.end(), 0);
        for (int j = 0; j < size; ++j) left[j] = !composite[i*size+j];
        ntt.forward(left);
        write_block(path(i), left);
        std::cout << "stored transform " << i+1 << '/' << blocks << '\n';
    }

    Summary all, previous, extension;
    Word two_before = 0, one_before = 0;
    std::uint64_t hash = 14695981039346656037ULL;
    for (int s = 0; s < blocks; ++s) {
        std::fill(total.begin(), total.end(), 0);
        for (int i = 0; 2*i <= s; ++i) {
            int j = s-i;
            read_block(path(i), left);
            if (i != j) read_block(path(j), right);
            for (int t = 0; t < length; ++t) {
                Word product = multiply(left[t], i == j ? left[t] : right[t]);
                total[t] = add(total[t], i == j ? product : add(product, product));
            }
        }
        ntt.inverse(total);
        Summary block;
        for (int j = 0; j < size; ++j) {
            Word k = s*size+j+1, ordered = add(total[j], carry[j]);
            carry[j] = total[size+j];
            Word diagonal = (k % 2 == 1 && !composite[k/2]);
            if ((ordered + diagonal) % 2 || ordered > k) throw std::runtime_error("Invalid ordered count");
            Word g = (ordered + diagonal)/2;
            if (k <= 600 || k == 12345 || k == 1000000 || k == previous_limit || k == Word(limit)) {
                Word independent = 0;
                for (Word p = 3; p <= k; p += 2) independent += !composite[p/2] && !composite[(2*k-p)/2];
                if (independent != g) throw std::runtime_error("Direct counting mismatch");
                if (k > 600) std::cout << "direct " << k << ' ' << g << '\n';
            }
            for (int shift = 0; shift < 32; shift += 8) {
                hash ^= (g >> shift) & 255;
                hash *= 1099511628211ULL;
            }
            if (k >= 14) {
                Word start = k-2;
                all.observe(start, two_before, one_before, g);
                block.observe(start, two_before, one_before, g);
                (start <= previous_limit ? previous : extension).observe(start, two_before, one_before, g);
                if (two_before == one_before && one_before == g)
                    std::cout << "WITNESS " << start << ' ' << g << '\n';
            }
            two_before = one_before;
            one_before = g;
        }
        std::cout << "block_end_k " << (s+1)*size-2 << " checked adjacent_equal triple_equal min_spread at counts ";
        block.print();
        std::cout << " hash " << std::hex << hash << std::dec << std::endl;
    }
    std::cout << "overlap "; previous.print();
    std::cout << "\nextension "; extension.print();
    std::cout << "\nall "; all.print();
    std::cout << " hash " << std::hex << hash << std::dec << '\n';
    for (int i = 0; i < blocks; ++i) std::filesystem::remove(path(i));
}
