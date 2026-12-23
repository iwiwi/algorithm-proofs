// Interpreter for small tests of the Lean instruction table.
// Equality of values is structural. The memo table is only a simulator
// optimization. A hit contributes exactly the same charge as a full call.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iterator>
#include <set>
#include <stdexcept>
#include <utility>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for the simulator.
#endif

using std::cin;
using std::cout;
using std::cerr;
using std::string;
using std::vector;
using Key = int64_t;
using Id = uint32_t;
using Map = std::map<Key, Id>;

// For small examples only. Arithmetic stays strictly inside the
// signed 64-bit limits. The abstract charges can be much larger.
static Key narrow(__int128 n) {
    assert(std::numeric_limits<Key>::min() < n && n < std::numeric_limits<Key>::max());
    return Key(n);
}

static uint32_t bits(Key x) {
    return std::max(2, 1 + int(std::bit_width(uint64_t(x < 0 ? -x : x))));
}

static string path(Key x) {
    const bool neg = x < 0;
    uint64_t n = neg ? -x : x + 1;
    int len = int(std::bit_width(n)) - 1;
    string a(len+1, neg ? '0' : '1');
    a += neg ? '1' : '0';
    for (int i=len-1; i>=0; --i)
        a += ((n >> i & 1) ^ neg) ? '1' : '0';
    return a;
}

struct Bill {
    std::array<uint64_t, 3> part{};
    Bill(uint64_t n=0) { part[0]=n; }
    Bill& operator+=(const Bill& other) {
        unsigned __int128 carry=0;
        for (int i=0; i<3; i++) {
            carry += part[i];
            carry += other.part[i];
            part[i]=uint64_t(carry);
            carry >>= 64;
        }
        assert(!carry);
        return *this;
    }
    string str() const {
        auto c=part;
        string s;
        do {
            unsigned __int128 rem=0;
            for (int i=2; i>=0; --i) {
                rem=(rem<<64) + c[i];
                c[i]=uint64_t(rem/10);
                rem%=10;
            }
            s.push_back(char('0'+int(rem)));
        } while (c[0] || c[1] || c[2]);
        std::reverse(s.begin(),s.end());
        return s;
    }
};

struct Result {
    Id value;
    Bill work;
};

enum Kind : uint32_t { NIL, NUM, SYM, PAIR, DICT };
struct Value {
    Kind kind;
    Id second;
    Key first;
};

enum Op {
    Copy, Nil, Lit, Left, Right, Null, Order, Empty, Get, Set, Prev, Next,
    Add, Sub, Mul, Div, Rem, Le, Both, Seq, Branch, Loop, Path, Fork
};
const vector<string> names = {"copy","nil","lit","left","right","null","order",
    "empty","get","set","prev","next","add","sub","mul","div","rem","le",
    "both","seq","branch","loop","path","fork"};

struct Code {
    Op op;
    uint32_t v[4]{};
    bool cache=false;
};

struct Slot {
    uint64_t key;
    Result result;
};

static uint64_t bucket(uint64_t x) {
    x ^= x >> 31;
    x *= 0x9e3779b97f4a7c15ULL;
    x ^= x >> 29;
    x *= 0x9e3779b97f4a7c15ULL;
    return x ^ (x >> 32);
}

class Program {
    static constexpr size_t slots = 1u << 22;
    vector<Slot> memo = vector<Slot>(slots);
    static constexpr size_t protectedSlots = 1u << 20;
    struct Last {
        Slot entry;
        uint64_t age;
        uint64_t expense;
    };
    vector<Last> expensive=vector<Last>(protectedSlots);
    vector<Id> roots, recycled;
    size_t limit=6500000;
    vector<Code> table;
    Id init, edit, report, listing, state=0;
    vector<Value> values = {{NIL,0,0}};
    vector<Map> maps;
    std::unordered_map<Key, Id> nums,syms;
    std::unordered_map<uint64_t,Id> pairs;
    std::map<Map,Id> dicts;
    Id zero,one,empty;
    uint64_t steps=0;

    Id fresh(Value v) {
        if (!recycled.empty()) {
            Id i=recycled.back();
            recycled.pop_back();
            values[i]=v;
            return i;
        }
        if (values.size() >= 13500000) throw std::runtime_error("simulator value limit");
        values.push_back(v);
        return Id(values.size()-1);
    }
    Id num(Key x) {
        auto [i, add]=nums.try_emplace(x,0);
        if (add) i->second=fresh({NUM,0,x});
        return i->second;
    }
    Id sym(Key x) {
        assert(x>=0);
        auto [i, add]=syms.try_emplace(x,0);
        if (add) i->second=fresh({SYM,0,x});
        return i->second;
    }
    Id pair(Id x, Id y) {
        uint64_t k=(uint64_t(x)<<32) | y;
        auto [i, add]=pairs.try_emplace(k,0);
        if (add) i->second=fresh({PAIR,y,x});
        return i->second;
    }
    Id dict(Map d) {
        auto [i, add]=dicts.try_emplace(d,0);
        if (add) {
            i->second=fresh({DICT,0,Key(maps.size())});
            maps.push_back(std::move(d));
        }
        return i->second;
    }
    Id fst(Id x) const { assert(values[x].kind==PAIR); return Id(values[x].first); }
    Id snd(Id x) const { assert(values[x].kind==PAIR); return values[x].second; }
    Key read(Id x, Kind k=NUM) const {
        assert(values[x].kind==k);
        return values[x].first;
    }

    // Interned dictionaries and scalars live for the whole simulation.
    // Pairs are recycled only when unreachable from calls in progress,
    // retained memo entries, dictionaries and the current state.
    void reclaim() {
        for(auto& w:memo) w.key=0;
        vector<char> marked(values.size());
        vector<Id> stack=roots;
        stack.push_back(state);
        for(auto& w:expensive) {
            if(w.entry.key==0) continue;
            if (steps-w.age>100000000 && w.expense<100000) { w.entry.key=0; continue; }
            stack.push_back(Id(w.entry.key));
            stack.push_back(w.entry.result.value);
        }
        for (const Map& d:maps)
            for (auto& item:d) stack.push_back(item.second);
        while(!stack.empty()) {
            Id x=stack.back();
            stack.pop_back();
            if(marked[x]) continue;
            marked[x]=1;
            if(values[x].kind==PAIR) {
                stack.push_back(fst(x));
                stack.push_back(snd(x));
            }
        }
        for(Id i=1; i<values.size(); ++i) {
            if(marked[i] || values[i].kind!=PAIR) continue;
            pairs.erase((uint64_t(fst(i))<<32)|snd(i));
            values[i].kind=NIL;
            recycled.push_back(i);
        }
        limit=std::max(limit,values.size()-recycled.size()+3000000);
    }

    Result run(Id p,Id a) {
        roots.push_back(a);
        if (values.size()>=limit && recycled.empty()) reclaim();
        auto r=exec(p,a);
        roots.pop_back();
        return r;
    }
    Result exec(Id p, Id a) {
        const Code& c=table[p];
        ++steps;
        if (!c.cache) return dispatch(p,c,a);
        const uint64_t key=(uint64_t(p)<<32) | a;
        Slot& prev=memo[bucket(key)&(slots-1)];
        if (key==prev.key) {
            return prev.result;
        }
        auto& hot=expensive[(bucket(key)>>24)&(protectedSlots-1)];
        if (key==hot.entry.key) {
            hot.age=steps;
            prev=hot.entry;
            return prev.result;
        }
        uint64_t start=steps;
        Result out=dispatch(p,c,a);
        prev={key,out};
        if (steps-start>=400 && (hot.entry.key==0 || hot.expense<=steps-start ||
                                    steps-hot.age>1000000))
            hot={prev,steps,steps-start};
        return out;
    }
    Result dispatch(Id p, const Code& c, Id a) {
        const auto& f=c.v;
        switch(c.op) {
        case Copy: return {a,1};
        case Nil: return {0,1};
        case Lit: return {num(f[0]),bits(f[0])};
        case Left: return {fst(a),1};
        case Right: return {snd(a),1};
        case Null: return {a==0 ? one : zero,1};
        case Order: return {num(read(fst(a),SYM)<=read(snd(a),SYM)),1};
        case Empty: return {empty,1};
        // Extensional simulation of the trie on reachable tables. A search
        // uses the encoded near bound and at most one far comparison.
        case Get: case Set: case Prev: case Next: {
            const Map& d=maps[read(fst(a),DICT)];
            if(c.op==Get) {
                Key k=read(snd(a));
                auto i=d.find(k);
                return {i==d.end()?0:i->second, 8*bits(k)+path(k).size()+1};
            }
            Key x=read(fst(snd(a)));
            Id v=snd(snd(a));
            if (c.op==Set) {
                Map copy=d;
                if(v==0) copy.erase(x);
                else copy[x]=v;
                return {dict(std::move(copy)),8*bits(x)+path(x).size()+1};
            }
            Key y=read(v);
            bool rev=c.op==Prev;
            uint64_t bill=8*(bits(x)+bits(y))+path(rev?y:x).size()+1;
            auto i=rev ? d.upper_bound(y) : d.lower_bound(x);
            if (rev) {
                if (i==d.begin()) return {0,bill};
                --i;
            }
            if (i==d.end()) return {0,bill};
            Key z=i->first;
            auto u=path(z), w=path(rev?x:y);
            auto mismatch=std::mismatch(u.begin(),u.end(),w.begin(),w.end());
            bill+=1+std::distance(u.begin(),mismatch.first);
            return {x<=z && z<=y?num(z):0,bill};
        }
        case Add: case Sub: case Mul: case Div: case Rem: case Le: {
            Key x=read(fst(a)), y=read(snd(a)), z=0;
            switch (c.op) {
            case Add: z=narrow(__int128(x)+y); break;
            case Sub: z=narrow(__int128(x)-y); break;
            case Mul: z=narrow(__int128(x)*y); break;
            case Le: z=x<=y; break;
            default: {
                Key mod=y ? x%y : x;
                if (mod<0 && y) mod+=y<0?-y:y;
                z=c.op==Rem?mod:(y?narrow((__int128(x)-mod)/y):0);
            }
            }
            auto w=bits(x)+bits(y);
            return {num(z),w*w};
        }
        case Both: case Seq: {
            auto x=run(f[0],a);
            roots.push_back(x.value);
            auto y=run(f[1],c.op==Both?a:x.value);
            roots.pop_back();
            x.work+=y.work;
            x.work+=1;
            return {c.op==Both?pair(x.value,y.value):y.value,x.work};
        }
        case Loop: {
            auto x=run(f[0],a);
            Id flag=fst(x.value), out=snd(x.value);
            x.work+=1;
            if (flag==zero) return {out,x.work};
            assert(flag==one);
            auto y=run(p,out);
            y.work+=x.work;
            return y;
        }
        case Branch: case Fork: case Path: {
            auto t=run(f[0],a);
            t.work+=1;
            assert(t.value==zero || t.value==one);
            if(c.op==Branch || t.value==zero) {
                auto z=run(f[c.op==Branch && t.value==zero ? 2 : 1],a);
                z.work+=t.work;
                return z;
            }
            auto u=run(f[2],a);
            t.work+=u.work;
            bool fork=c.op==Fork;
            roots.push_back(u.value);
            auto x=run(p,fork ? fst(u.value) : u.value);
            roots.pop_back();
            t.work+=x.work;
            if (fork) {
                roots.push_back(x.value);
                auto y=run(p,snd(u.value));
                roots.pop_back();
                t.work+=y.work;
                x.value=pair(x.value,y.value);
            }
            auto z=run(f[3],pair(a,x.value));
            z.work+=t.work;
            return z;
        }
        }
        throw std::runtime_error("bad instruction");
    }

public:
    Program(const string& filename) {
        std::ifstream in(filename);
        uint32_t n=0;
        in>>n>>init>>edit>>report>>listing;
        assert(in && n>0 && init<n && edit<n && report<n && listing<n);
        table.resize(n);
        vector<uint32_t> uses(n);
        for(Id p=0;p<n;p++) {
            string op;
            in>>op;
            auto it=std::find(names.begin(),names.end(),op);
            assert(it!=names.end());
            Code& c=table[p];
            c.op=Op(it-names.begin());
            if (c.op==Lit) {
                Key literal;
                in>>literal;
                assert(in && literal>=0 && literal<=std::numeric_limits<Id>::max());
                c.v[0]=Id(literal);
            }
            int k=c.op==Loop ? 1 : (c.op==Fork || c.op==Path) ? 4 :
                c.op==Branch ? 3 : (c.op==Both || c.op==Seq) ? 2 : 0;
            for(int i=0;i<k;++i) {
                in>>c.v[i];
                assert(c.v[i]<p);
                uses[c.v[i]]++;
            }
            assert(in);
        }
        for(Id p=0;p<n;p++) {
            Op op=table[p].op;
            table[p].cache=op>=Both && (uses[p]>1 || op>=Loop);
        }
        zero=num(0);
        one=num(1);
        empty=dict({});
    }
    // The live set is an external check on legality and returned records.
    // No interpreter instruction reads it.
    std::map<Key, std::pair<Key,Key>> live;
    Id job() {
        Key h,l,r;
        cin>>h>>l>>r;
        assert(cin && h>=0 && l>=0 && l<r);
        auto added=live.emplace(h,std::make_pair(l,r));
        assert(added.second);
        return pair(sym(h),pair(sym(l),sym(r)));
    }

    void show(Key answer, const Bill& work) {
        const auto picked=run(listing,state);
        std::set<Key> emitted;
        std::map<Key,Key> changes;
        cout<<answer<<" "<<work.str()<<" "<<picked.work.str();
        for(Id p=picked.value;p!=0;p=snd(p)) {
            Id j=fst(p);
            Key h=read(fst(j),SYM), l=read(fst(snd(j)),SYM), r=read(snd(snd(j)),SYM);
            assert(live.at(h)==std::make_pair(l,r));
            assert(emitted.insert(h).second);
            ++changes[l];
            --changes[r];
            cout<<" "<<h<<" "<<l<<" "<<r;
        }
        assert(answer>=0 && emitted.size()==size_t(answer));
        Key depth=0;
        for(auto [_,delta]:changes) {
            depth+=delta;
            assert(depth>=0 && depth<=2);
        }
        cout<<std::endl;
    }

    void execute() {
        string action;
        while(cin>>action) {
            Result r;
            if(action=="init") {
                live.clear();
                Key m;
                cin>>m;
                assert(cin && m>=0);
                vector<Id> list;
                for(Key i=0;i<m;i++) list.push_back(job());
                Id s=0;
                while(!list.empty()) {
                    s=pair(list.back(),s);
                    list.pop_back();
                }
                r=run(init,s);
            } else {
                assert(state!=0);
                Id u;
                if (action=="+") u=pair(one,job());
                else {
                    assert(action=="-");
                    Key id;
                    cin>>id;
                    assert(cin && live.erase(id)==1);
                    u=pair(zero,sym(id));
                }
                r=run(edit,pair(state,u));
                if(fst(r.value)==one) {
                    auto y=run(init,snd(r.value));
                    y.work+=r.work;
                    r=y;
                } else {
                    assert(fst(r.value)==zero);
                    r.value=snd(r.value);
                }
            }
            state=r.value;
            auto y=run(report,state);
            r.work+=y.work;
            show(read(y.value),r.work);
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=2) {
        cerr<<"Expected a program table path.\n";
        return 2;
    }
    try {
        Program vm(argv[1]);
        vm.execute();
    } catch(const std::exception& e) {
        cerr<<e.what()<<"\n";
        return 1;
    }
}
