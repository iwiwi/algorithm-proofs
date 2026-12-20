#!/usr/bin/env python3
"""Relay trial witnesses to a second interval checker without a trace file.

Only the generated translation unit is changed. Each replacement is unique.
The added calls consume data and abort if any of the second tests fails.
"""
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text(encoding="utf-8")


def insert(old, new):
    global source
    if source.count(old) != 1:
        raise ValueError(old)
    source = source.replace(old, new)


insert('struct Work{', '''#include "second.hpp"
struct Work{
    replay::Validator observer;
    Int success=-1;
    static replay::Allowance send(const Kid& a){
        using replay::mid;
        return {mid(a.z),mid(a.F),mid(a.Fl),mid(a.mass),mid(a.prev)};
    }''')
insert('return l.price(p+u,u,a)+r.price(p+u,u,b)+up(B,u)-base;', '''
            Int result=l.price(p+u,u,a)+r.price(p+u,u,b)+up(B,u)-base;
            if(result<=0)success=u;
            return result;''')
insert('++calls;', '''++calls;
        observer.enter(state,fold,tail,a,b,lo,hi);''')
insert('down(s.p0,Q+lo)>HALF)return true;', '''down(s.p0,Q+lo)>HALF){
            observer.prune();
            return true;
        }''')
insert('Int extra=up(up(hi,', '''observer.hints(send(l.kid),send(r.kid));
        Int extra=up(up(hi,''')
insert('if(!check(base,p,kl,kr,B,last,err,hint,depth)){',
       '''success=-1;
            if(check(base,p,kl,kr,B,last,err,hint,depth)){
                require(success>=0);
                observer.accept(row,success);
            }else{''')
insert('r.boundedPrice(p,xi)<=base)continue;', '''r.boundedPrice(p,xi)<=base){
                        observer.accept(row,-1);
                        continue;
                    }''')
insert('Int m=(a+b)/2;', 'Int m=(a+b)/2; observer.split(true,m);')
insert('Int m=(lo+hi)/2;', 'Int m=(lo+hi)/2; observer.split(false,m);')
insert('state=job%5;', 'observer.start(job); state=job%5;')
insert('Certificate c(argv[1]);', 'replay::initialize(argv[1]); Certificate c(argv[1]);')
insert('int passed=0;', 'Int checked=0; int passed=0;')
insert('trials,passed)', 'trials,passed,checked)')
insert('if(ok)++passed;', '''if(ok){w.observer.finish(w.calls); ++passed; checked+=w.observer.tests;}''')
insert('if(passed!=stop-start)', '''std::cout<<"Rechecked "<<checked<<" rectangle witnesses"<<std::endl;
    if(passed!=stop-start)''')

sys.stdout.write(source)
