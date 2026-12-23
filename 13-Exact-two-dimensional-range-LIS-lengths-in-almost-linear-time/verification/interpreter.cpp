// Independent test interpreter for the fixed expression printed by Export.lean.
// It uses exact maps and an explicit stack. The Lean proof
// concerns the Run relation. This implementation is for differential tests.
#include <algorithm>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using Word = std::int32_t;
using Cell = std::pair<Word, Word>;
enum class Op {
    Seq, Fork, Test, Fn, Again, Id, Lit, Left, Right, IsPair,
    Add, Sub, Mul, Div, Lt, Max, Eq
};

struct Node {
    Op op;
    int first = 0, second = 0, third = 0;
    Word literal = 0;
};

struct Program {
    std::vector<Node> tree;
    std::map<std::tuple<Op, int, int, int, Word>, int> names;
    int root;
    explicit Program(std::istream& source) {
        root = parse(source);
        std::string extra;
        if (source >> extra) throw std::runtime_error("trailing expression");
    }

    int parse(std::istream& source) {
        static const std::map<std::string, Op> ops = {
            {"seq", Op::Seq}, {"fork", Op::Fork}, {"test", Op::Test}, {"fn", Op::Fn},
            {"again", Op::Again}, {"id", Op::Id}, {"left", Op::Left}, {"right", Op::Right},
            {"pair?", Op::IsPair}, {"add", Op::Add}, {"sub", Op::Sub}, {"mul", Op::Mul},
            {"div", Op::Div}, {"lt", Op::Lt}, {"max", Op::Max}, {"eq", Op::Eq}
        };
        std::string name;
        if (!(source >> name)) throw std::runtime_error("missing expression");
        Node n{Op::Lit};
        if (name.substr(0, 3) == "lit") n.literal = std::stoi(name.substr(3));
        else n.op = ops.at(name);
        if (n.op == Op::Fn) n.first = parse(source);
        if (n.op == Op::Seq || n.op == Op::Fork || n.op == Op::Test) {
            n.first = parse(source);
            n.second = parse(source);
            if (n.op == Op::Test) n.third = parse(source);
        }
        auto key = std::make_tuple(n.op, n.first, n.second, n.third, n.literal);
        auto [it, fresh] = names.emplace(key, int(tree.size()));
        if (fresh) tree.push_back(n);
        return it->second;
    }
};

// Testing only. Equal keys are checked exactly even after bucket collisions.
// The word bound in the paper uses deterministic paths, independently of
// the speed of these tables.
struct PairHash {
    template<class A, class B>
    std::size_t operator()(const std::pair<A, B>& key) const noexcept {
        std::uint64_t x = std::uint64_t(key.first) * 0x9e3779b97f4a7c15ULL;
        x ^= std::uint64_t(key.second) + (x << 6) + (x >> 2);
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        return std::size_t(x ^ (x >> 31));
    }
};

// One-based indices. Entries with identical keys are always compared in full.
// Rows are appended, so the newest row in its chain is the first to undo.
struct PairRow {
    Cell key;
    std::uint32_t next;
};
struct CallRow {
    Cell key;
    std::uint32_t next;
    Word answer;
};

template<class Row>
class ExactTable {
    std::deque<Row> rows;
    std::vector<std::uint32_t> heads = std::vector<std::uint32_t>(32);

    std::size_t slot(Cell key) const {
        return PairHash{}(key) & (heads.size() - 1);
    }
    void expand() {
        heads.assign(2 * heads.size(), 0);
        for (std::uint32_t i = 0; i < rows.size(); ++i) {
            auto& head = heads[slot(rows[i].key)];
            rows[i].next = head;
            head = i + 1;
        }
    }

public:
    std::size_t size() const { return rows.size(); }
    const Row& at(std::uint32_t i) const { return rows.at(i - 1); }
    std::uint32_t find(Cell key) const {
        for (auto i = heads[slot(key)]; i; i = rows[i - 1].next)
            if (rows[i - 1].key == key) return i;
        return 0;
    }
    std::uint32_t insert(Row row) {
        if (size() >= std::size_t(std::numeric_limits<Word>::max()))
            throw std::overflow_error("test table overflow");
        if (size() == 2 * heads.size()) expand();
        auto& head = heads[slot(row.key)];
        row.next = head;
        rows.push_back(row);
        return head = std::uint32_t(size());
    }
    void restore(std::size_t count) {
        if (count > size()) throw std::runtime_error("lost an old entry");
        while (count < size()) {
            const auto& last = rows.back();
            auto& head = heads[slot(last.key)];
            if (head != size()) throw std::runtime_error("broken rollback order");
            head = last.next;
            rows.pop_back();
        }
    }
};

struct Machine {
    const Program& code;
    const Word cap;
    ExactTable<PairRow> cells;
    ExactTable<CallRow> cache;
    std::uint64_t work = 0, hits = 0;
    std::size_t peak = 0;

    Machine(const Program& p, Word n) : code(p), cap(1024 * (n + 1)) {}

    struct Mark { std::size_t cells, calls; };
    Mark mark() const { return {cells.size(), cache.size()}; }
    void restore(Mark m) {
        cache.restore(m.calls);
        cells.restore(m.cells);
    }

    // Natural numbers are nonnegative, interned pairs use negative handles.
    Word pair(Word a, Word b) {
        Cell key{a, b};
        auto id = cells.find(key);
        if (!id) id = cells.insert({key, 0});
        return -Word(id);
    }
    Word number(Word x) const { return std::max(x, Word{0}); }
    Word left(Word x) const { return x < 0 ? cells.at(-x).key.first : 0; }
    Word right(Word x) const { return x < 0 ? cells.at(-x).key.second : 0; }

    Word primitive(const Node& n, Word x) const {
        Word a = number(left(x)), b = number(right(x));
        switch (n.op) {
        case Op::Id: return x;
        case Op::Lit: return std::min(n.literal, cap);
        case Op::Left: return left(x);
        case Op::Right: return right(x);
        case Op::IsPair: return x < 0;
        case Op::Add: return std::min(a + b, cap);
        case Op::Sub: return std::max(a - b, Word{0});
        case Op::Mul: return b && a > cap / b ? cap : a * b;
        case Op::Div: return b ? a / b : 0;
        case Op::Lt: return a < b;
        case Op::Max: return std::max(a, b);
        case Op::Eq: return left(x) == right(x);
        default: throw std::runtime_error("expected primitive");
        }
    }

    struct Frame {
        int function, expr;
        Word x, saved = 0;
        int stage = 0;
    };
    Word run(Word input, int entry) {
        std::vector<Frame> stack{{entry, entry, input}};
        Word y = 0;
        while (!stack.empty()) {
            peak = std::max(peak, stack.size());
            Frame& f = stack.back();
            const Node& n = code.tree[f.expr];
            if (f.stage == 0) ++work;
            switch (n.op) {
            case Op::Seq: case Op::Fork: case Op::Test:
                if (f.stage == 0) {
                    f.stage = 1;
                    stack.push_back({f.function, n.first, f.x});
                    continue;
                }
                if (f.stage == 1) {
                    f.saved = y;
                    f.stage = 2;
                    int next = n.op == Op::Test && !number(y) ? n.third : n.second;
                    stack.push_back({f.function, next, n.op == Op::Seq ? y : f.x});
                    continue;
                }
                if (n.op == Op::Fork) y = pair(f.saved, y);
                break;
            case Op::Fn: case Op::Again: {
                int g = n.op == Op::Fn ? n.first : f.function;
                auto key = std::make_pair(g, f.x);
                if (f.stage == 0) {
                    auto id = cache.find(key);
                    if (!id) {
                        f.stage = 1;
                        stack.push_back({g, g, f.x});
                        continue;
                    }
                    ++hits;
                    y = cache.at(id).answer;
                } else {
                    if (cache.find(key))
                        throw std::runtime_error("a pending call was recomputed");
                    cache.insert({key, 0, y});
                }
                break;
            }
            default:
                y = primitive(n, f.x);
            }
            stack.pop_back();
        }
        return y;
    }
};

int main(int argc, char** argv) {
    const bool slabs = argc == 3 && std::string(argv[2]) == "--slabs";
    const bool reporting = argc == 3 && std::string(argv[2]) == "--report";
    const bool independent = reporting || (argc == 3 && std::string(argv[2]) == "--static");
    if (argc != 2 && !independent && !slabs)
        throw std::runtime_error("expected a program file and optional --static, --slabs or --report");
    std::ifstream source(argv[1]);
    Program program(source);
    const auto& root = program.tree.at(program.root);
    if (independent && root.op != Op::Fork)
        throw std::runtime_error("expected a pair of programs");
    Word n, m;
    while (std::cin >> n >> m) {
        if (n < 0 || n >= std::numeric_limits<Word>::max() / 2048 || m < 0)
            throw std::runtime_error("unsupported test size");
        Machine vm(program, n);
        std::vector<Word> a(static_cast<std::size_t>(n));
        for (auto& value : a) std::cin >> value;
        if (!std::cin) throw std::runtime_error("short test input");
        Word word = 0, queries = 0;
        for (auto it = a.rbegin(); it != a.rend(); ++it) word = vm.pair(*it, word);
        auto readRect = [&]() {
            Word l, r, low, high;
            if (!(std::cin >> l >> r >> low >> high))
                throw std::runtime_error("short query input");
            Word x = vm.pair(l, r), y = vm.pair(low, high);
            return vm.pair(x, y);
        };
        std::vector<Word> answers, emitted;
        std::size_t maxCells = 0, maxEntries = 0;
        if (independent) {
            Word status = vm.run(vm.pair(n, vm.pair(word, 0)), root.first);
            if (status != 0) throw std::runtime_error("wrong initialization result");
            auto base = vm.mark();
            for (Word j = 0; j < m; ++j) {
                Word single = vm.pair(readRect(), 0);
                Word answer = vm.run(vm.pair(n, vm.pair(word, single)), root.second);
                if (reporting) {
                    if (answer >= 0) throw std::runtime_error("missing report");
                    Word width = vm.left(answer);
                    Word value = vm.right(answer);
                    if (width <= n || value >= 0) throw std::runtime_error("bad report");
                    answer = vm.left(value);
                    auto strings = vm.right(value);
                    if (strings >= 0) throw std::runtime_error("missing strings");
                    std::size_t old = emitted.size();
                    for (bool flip : {false, true}) {
                        std::vector<Word> stack{flip ? vm.right(strings) : vm.left(strings)};
                        std::size_t visits = 0;
                        auto start = emitted.size();
                        while (!stack.empty()) {
                            Word w = stack.back();
                            stack.pop_back();
                            ++visits;
                            if (w < 0) {
                                Word a = vm.left(w), b = vm.right(w);
                                if (!a || !b) throw std::runtime_error("empty child");
                                stack.push_back(flip ? a : b);
                                stack.push_back(flip ? b : a);
                            } else if (w) {
                                emitted.push_back(flip ? width+1-w : w);
                            }
                            if (emitted.size()-old > std::size_t(n))
                                throw std::runtime_error("oversized report");
                        }
                        std::size_t length = emitted.size()-start;
                        if (visits != (length ? 2*length-1 : 1))
                            throw std::runtime_error("wrong expansion cost");
                    }
                    if (Word(emitted.size()-old) != answer)
                        throw std::runtime_error("inconsistent length");
                }
                if (answer < 0) throw std::runtime_error("expected numeric answer");
                answers.push_back(answer);
                maxCells = std::max(maxCells, vm.cells.size());
                maxEntries = std::max(maxEntries, vm.cache.size());
                vm.restore(base);
            }
        } else {
            std::vector<Word> q(static_cast<std::size_t>(m));
            for (auto& rect : q) rect = readRect();
            for (auto it = q.rbegin(); it != q.rend(); ++it) queries = vm.pair(*it, queries);
            Word out = vm.run(vm.pair(n, vm.pair(word, queries)), program.root);
            Word count = slabs && !m ? 1 : m;
            for (Word j = 0; j < count; ++j) {
                if (out >= 0 || vm.left(out) < 0)
                    throw std::runtime_error("bad result encoding");
                answers.push_back(vm.left(out));
                out = vm.right(out);
            }
            if (out != 0) throw std::runtime_error("bad list terminator");
        }
        std::cout << vm.work << ' ' << std::max(maxCells, vm.cells.size())
                  << ' ' << std::max(maxEntries, vm.cache.size())
                  << ' ' << vm.hits << ' ' << vm.peak;
        for (Word value : answers) std::cout << ' ' << value;
        for (Word value : emitted) std::cout << ' ' << value;
        std::cout << '\n' << std::flush;
    }
}
