// A test interpreter for the Lean step function, independent of the source interpreter.
// These tests use the derived word width. A value reaching the narrower
// native limit is a test failure. The interpreter is outside the proof.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Pair = std::array<Word, 2>;

void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

Word add(Word x, Word y) {
    require(y <= std::numeric_limits<Word>::max() - x, "native addition overflow");
    return x + y;
}

Word multiply(Word x, Word y) {
    if (y) require(x <= std::numeric_limits<Word>::max() / y, "native product overflow");
    return x * y;
}

struct Row { int op, a, b, c; };

struct Program {
    Word offset, slope, mass;
    int pre, ask;
    std::vector<Row> code;

    int observe = -1, insert = -1;
    int find(int op, int a = 0, int b = 0, int c = 0) const {
        for (int i = 0; i < int(code.size()); ++i) {
            const Row& r = code[i];
            if (r.op == op && r.a == a && r.b == b && r.c == c) return i;
        }
        throw std::runtime_error("unrecognized digit program");
    }

    // Match both complete radix bodies by their exact expression trees.
    void matchDigits() {
        int s[6];
        for (int i = 0; i < 6; ++i) s[i] = find(1, i);
        int zero = find(0), one = find(0, 1), base = find(31, zero);
        auto digit = [&](int i) { return find(26, s[i], base); };
        int pick = find(35, s[4], digit(5));
        int go = find(6, s[4], find(6, find(25, s[3], base), find(6, s[5],
            find(6, pick, find(6, find(23, s[4], one), find(5))))));
        observe = find(7, s[0], go, find(11, s[1]));
        int node = find(7, s[2], s[2], find(21, zero, zero));
        int link = find(6, node, find(6, find(33, digit(4)), find(36, s[1], s[2])));
        insert = find(7, s[0], find(6, go, link), find(21, s[4], zero));
    }

    explicit Program(std::istream& in) {
        int length;
        require(bool(in >> offset >> slope >> mass >> pre >> ask >> length), "no header");
        require(length > 0 && std::min(pre, ask) >= 0 && std::max(pre, ask) < length, "bad roots");
        std::vector<Word> size;
        for (int i = 0; i < length; ++i) {
            Row r;
            require(bool(in >> r.op >> r.a >> r.b >> r.c), "missing row");
            require(std::min({r.a, r.b, r.c}) >= 0, "negative fields");
            require(r.op >= 0 && r.op != 9 && r.op <= 36, "bad opcode");
            require(r.op != 4 || r.a < 5, "bad register");
            Word m = 8;
            if (r.op <= 1) m = add(m, r.a);
            if (r.op >= 6) m = add(m, size.at(r.a));
            if ((r.op >= 6 && r.op <= 8) || (20 <= r.op && r.op <= 30) || r.op >= 34) m = add(m, size.at(r.b));
            if (r.op == 7) m = add(m, size.at(r.c));
            size.push_back(m);
            code.push_back(r);
        }
        require(mass == (pre == ask ? size[pre] : add(size[pre], size[ask])), "wrong syntax mass");
        std::string rest;
        require(!(in >> rest), "unexpected instructions");
    }
};

// Two bits per logical row store links to the preceding row in columns
// zero and one. Blocks avoid doubling a large buffer during growth.
// Non-adjacent links and higher columns are handled by the sparse map.
struct Links {
    static constexpr Word per = 4096;
    using Block = std::array<Word, per>;
    std::deque<Block> blocks;
    Word count = 0;

    Word size() const { return count; }
    void append() {
        if (!(count % (32*per))) blocks.push_back(Block{});
        ++count;
    }
    void truncate(Word n) {
        require(n <= count, "invalid shrink");
        blocks.resize((n + 32*per - 1) / (32*per));
        count = n;
    }
    bool has(Word row, Word col) const {
        return blocks[row/(32*per)][row/32 % per] & (Word(1) << (2*(row%32) + col));
    }
    void set(Word row, Word col, bool value) {
        Word& w = blocks[row/(32*per)][row/32 % per];
        Word mask = Word(1) << (2*(row%32) + col);
        if (value) w |= mask;
        else w &= ~mask;
    }
    // Number of consecutive links in column zero ending at this row,
    // within its packed word. Check only the low bit of each pair.
    Word consecutive(Word row) const {
        Word w = blocks[row/(32*per)][row/32 % per];
        Word gaps = (~w & 0x5555555555555555ULL) << (63 - 2*(row%32));
        return gaps ? std::countl_zero(gaps)/2 : row%32+1;
    }
    bool operator==(const Links&) const = default;
};

struct Machine {
    const Program& p;
    Word width, steps = 0, peak = 0, cursor = 0;
    std::array<Word, 5> regs{};
    std::vector<Pair> pairs;
    Links prev;
    std::unordered_map<Word, Word> extra;
    std::unordered_map<Word, Pair> records;
    std::vector<Word> allocated;
    bool inQuery = false;
    Word committedWrites = 0;
    std::vector<Word> locals, tape, emitted;
    Word base = 0, rounds = 0, pin = 0;
    std::vector<std::array<Word, 3>> log;

    bool present(Word row, Word col) const {
        return row && row < prev.size() && col < base;
    }

    Word index(Word row, Word col) const {
        return add(multiply(row-1, base), col);
    }

    Word fetch(Word row, Word col) const {
        if (col < 2 && prev.has(row, col)) return row-1;
        auto it = extra.find(index(row, col));
        return it == extra.end() ? 0 : it->second;
    }

    void write(Word row, Word col, Word value) {
        Word key = index(row, col);
        bool neighbor = value && col < 2 && value == row-1;
        if (col < 2) prev.set(row, col, neighbor);
        if (neighbor) {
            extra.erase(key);
        } else if (value) extra[key] = value;
        else extra.erase(key);
    }

    void rollback(std::size_t count) {
        while (log.size() > count) {
            auto a = log.back();
            log.pop_back();
            write(a[0], a[1], a[2]);
        }
        require(log.size() == count, "short undo stack");
    }

    Machine(const Program& program, Word n) : p(program) {
        Word height = 0;
        for (Word m = add(n, 1); m; m >>= 1) ++height;
        width = multiply(2, add(add(p.offset, multiply(p.slope, height)), 4));
        require(width >= 64, "interpreter expects width at least 64");
        pairs.push_back({0, 0});
        prev.append();
    }

    enum Return { Apply, Next, Combine, Save, Drop, Choose, Pass };
    struct Frame {
        Return kind;
        int body, pc;
        Word x;
    };

    Word unary(int op, Word x) {
        if (op < 14) {
            if (!(op % 2)) return x < pairs.size() ? pairs[x][op >= 12] : 0;
            auto it = records.find(x);
            return it == records.end() ? 0 : it->second[op >= 12];
        }
        if (op < 19) return regs[op-14] = x;
        if (op == 31) return base;
        if (op == 32) return rounds;
        if (op == 33) return pin = x;
        emitted.push_back(x);
        return x;
    }

    Word binary(int op, Word x, Word y) {
        switch (op) {
        case 20: case 21: {
            if (op == 20) {
                pairs.push_back({x,y});
                return pairs.size()-1;
            }
            Word row = prev.size();
            prev.append();
            if (x || y) {
                records.emplace(row, Pair{x,y});
                if (inQuery) allocated.push_back(row);
            }
            return row;
        }
        case 22: return add(x, y);
        case 23: return x >= y ? x-y : 0;
        case 24: return multiply(x, y);
        case 25: return y ? x/y : 0;
        case 26: return y ? x%y : x;
        case 27: return std::max(x, y);
        case 28: return std::min(x, y);
        case 29: return x < y;
        case 30: return x == y;
        case 34:
            if (prev.size() == 1) {
                base = std::max(base, x);
                rounds = y;
            }
            return 0;
        case 35: return present(x,y) ? fetch(x,y) : 0;
        case 36:
            if (present(x, pin)) {
                // Only the temporary query layer is ever undone.
                if (inQuery) log.push_back({x, pin, fetch(x, pin)});
                else ++committedWrites;
                write(x, pin, y);
            }
            pin = 0;
            return x;
        default: throw std::runtime_error("unknown instruction");
        }
    }

    std::vector<Pair> path;

    // Optional fast execution of the two radix bodies for larger tests.
    // This path is outside the proof. The default loop uses single steps.
    Word digits(bool put, Word& visits, Word stack) {
        require(locals.size() >= 5 && base >= 2, "invalid digit frame");
        auto arg = locals.rbegin();
        Word d = arg[0], row = arg[1], x = arg[2], y = arg[3], z = arg[4];
        require(d == rounds && d <= 1000000 && row < prev.size(), "wrong digit parameters");
        // Each deeper call holds a test, five binds and a call, plus
        // one extra bind for insertion. The leaf needs two more frames.
        peak = std::max(peak, add(stack, (put ? 8 : 7)*d + 2));
        path.clear();
        Word old = 0, left = d;
        while (left) {
            if (!row && (!put || !(x | y))) break;
            if (!put && !(x | y)) {
                Word count = std::min(left, prev.consecutive(row));
                if (count) {
                    row -= count;
                    left -= count;
                    continue;
                }
            }
            Word col = x % base;
            if (put) {
                path.push_back({row, col});
                if (row) ++old;
            }
            row = binary(35, row, col);
            x /= base;
            std::swap(x, y);
            --left;
        }
        // A read visits 4 nodes at the leaf and 23 per level. Insertion
        // visits 5 at the leaf, 37 for an old row, 39 for a new row.
        // A complete subtree of v visits takes 2v-1 transitions.
        Word v = put ? 5 + 39*d - 2*old : 4 + 23*d;
        visits = add(visits, v);
        steps = add(steps, 2*v-1);
        if (!put) return unary(11, row);
        Word out = binary(21, z, 0);
        while (left) {
            // All remaining ancestors are fresh, in column zero.
            Word parent = binary(21, 0, 0);
            if (inQuery) {
                pin = 0;
                out = binary(36, parent, out);
            } else {
                require(out == parent-1, "inconsistent new row");
                prev.set(parent, 0, true);
                ++committedWrites;
                pin = 0;
                out = parent;
            }
            --left;
        }
        for (auto i = path.rbegin(); i != path.rend(); ++i) {
            Word parent = (*i)[0] ? (*i)[0] : binary(21, 0, 0);
            pin = (*i)[1];
            out = binary(36, parent, out);
        }
        return out;
    }

    Word storage(std::size_t frames) const {
        return 24 + 2*(pairs.size()+prev.size()-2) + emitted.size() +
               4*frames + locals.size() + 3*(committedWrites+log.size());
    }

    Word run(int entry, std::vector<Word> input) {
        std::vector<Frame> stack;
        stack.reserve(1024);
        tape = std::move(input);
        cursor = 0;
        const Word baseline = storage(0);
        const Word rows = prev.size()-1, edits = committedWrites+log.size();
        const Word initial = steps;
        Word visits = 0;
        int body = entry, pc = entry;
        Word x = 0;
        while (true) {
            peak = std::max<Word>(peak, stack.size());
            require(storage(stack.size()) <= baseline + 8*(steps-initial), "space bound");
            require(prev.size()-1 <= rows + (steps-initial), "row bound");
            require(committedWrites+log.size() <= edits + (steps-initial), "write bound");
            if (pc < 0 && stack.empty()) break;
            if (pc >= 0 && pc == body && (pc == p.observe || pc == p.insert)) {
                x = digits(pc == p.insert, visits, stack.size());
                pc = -1;
                continue;
            }
            ++steps;
            if (pc >= 0) {
                ++visits;
                const Row& r = p.code[pc];
                switch (r.op) {
                case 0: x = r.a; break;
                case 1: x = std::size_t(r.a) < locals.size() ? locals[locals.size()-1-r.a] : 0; break;
                case 2: x = width; break;
                case 3: x = tape.at(cursor++); break;
                case 4: x = regs[r.a]; break;
                case 5:
                    stack.push_back({Pass, 0, 0, 0});
                    pc = body;
                    continue;
                case 8:
                    stack.push_back({Pass, 0, 0, 0});
                    body = r.a;
                    pc = r.b;
                    continue;
                default: {
                    Return tag = r.op == 6 ? Save : r.op == 7 ? Choose : (r.op < 20 || (31 <= r.op && r.op <= 33)) ? Apply : Next;
                    stack.push_back({tag, body, pc, 0});
                    pc = r.a;
                    continue;
                }
                }
                pc = -1;
                continue;
            }
            Frame& f = stack.back();
            const Row& r = p.code[f.pc];
            switch (f.kind) {
            case Apply: x = unary(r.op, x); break;
            case Next:
                f.kind = Combine;
                f.x = x;
                body = f.body;
                pc = r.b;
                continue;
            case Combine: x = binary(r.op, f.x, x); break;
            case Save:
                f.kind = Drop;
                locals.push_back(x);
                body = f.body;
                pc = r.b;
                continue;
            case Drop:
                require(!locals.empty(), "local stack underflow");
                locals.pop_back();
                break;
            case Choose:
                f.kind = Pass;
                body = f.body;
                pc = x ? r.b : r.c;
                continue;
            case Pass: break;
            }
            stack.pop_back();
        }
        require(steps-initial == multiply(2, visits)-1, "transition count");
        require(tape.size() == cursor && locals.empty(), "unclean return");
        return x;
    }

    void instance(Word n, std::size_t m, bool reporting, bool slabs) {
        bool fixed = p.pre != p.ask;
        require(fixed || m <= n, "batch exceeds permutation size");
        std::vector<Word> input{n, fixed ? 0 : m};
        for (Word i = 0, x; i < n; ++i) {
            require(bool(std::cin >> x), "missing input");
            input.push_back(x);
        }
        std::vector<std::vector<Word>> qs(m, std::vector<Word>(4));
        for (auto& q : qs) for (Word& x : q) {
            require(bool(std::cin >> x), "missing rectangle");
            if (!fixed) input.push_back(x);
        }
        require(run(p.pre, std::move(input)) == 0, "invalid initial reply");
        Word initial = steps;
        Word longest = 0;
        std::vector<Word> answers, allValues;
        if (fixed) {
            require(emitted.empty(), "output before any query");
            auto saved = regs;
            Word oldBase = base, oldRounds = rounds, oldPin = pin;
            auto edits = log.size();
            inQuery = true;
            const auto prepared = prev;
            const auto savedExtra = extra;
            const auto nrecords = records.size();
            auto a = pairs.size(), b = prev.size();
            for (auto& q : qs) {
                Word old = steps;
                answers.push_back(run(p.ask, std::move(q)));
                if (reporting) {
                    require(emitted.size() == answers.back(), "incorrect report length");
                    allValues.insert(allValues.end(), emitted.begin(), emitted.end());
                    emitted.clear();
                }
                longest = std::max(longest, steps-old);
                require(base == oldBase, "query changed the radix");
                rollback(edits);
                pin = oldPin;
                rounds = oldRounds;
                regs = saved;
                pairs.resize(a);
                for (Word row : allocated) records.erase(row);
                allocated.clear();
                for (std::size_t i = b; i < prev.size(); ++i)
                    require(!prev.has(i, 0) && !prev.has(i, 1), "uncleared scratch cell");
                prev.truncate(b);
            }
            require(emitted.empty(), "unexpected static output");
            require(prepared == prev && savedExtra == extra && nrecords == records.size(),
                    "damaged index or scratch space");
        } else {
            answers = emitted;
        }
        require(answers.size() == (slabs && !m ? 1 : m), "missing answers");
        Word charge = add(p.mass, multiply(add(32,base), add(n+1, add(initial, longest))));
        std::cout << steps << " " << initial << " " << longest << " " << peak << " " << charge << " " << base << " " << rounds;
        for (Word x : answers) std::cout << " " << x;
        for (Word x : allValues) std::cout << " " << x;
        std::cout << std::endl;
    }
};

int main(int argc, char** argv) {
    try {
        require(argc >= 2, "expected a compiled syntax file");
        bool reporting = false, digits = false, slabs = false;
        for (int i = 2; i < argc; ++i) {
            if (std::string(argv[i]) == "--report") reporting = true;
            else if (std::string(argv[i]) == "--slabs") slabs = true;
            else if (std::string(argv[i]) == "--digits") digits = true;
            else throw std::runtime_error("unknown interpreter flag");
        }
        std::ifstream in(argv[1]);
        Program p(in);
        if (digits) p.matchDigits();
        Word n, m;
        while (std::cin >> n >> m) Machine(p, n).instance(n, m, reporting, slabs);
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
