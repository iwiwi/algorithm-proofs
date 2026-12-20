module

public import Interval.StepLayers

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def before (i j : J τ) := decide (finish i ≤ finish j)

def op_lookup (s : Slots τ) (d : Nat) (k : Nat) :
    Instr τ .item :=
  match d with
  | 0 => .ret s.value
  | d+1 =>
    if k < 2^d then .go (.lookup s.left d k)
    else .go (.lookup s.right d (k-2^d))

def op_assign (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Instr τ .slots :=
  match d with
  | 0 => .ret (.item v)
  | d+1 =>
    if k < 2^d then .push (.assign s.left v d k) (.assignL s.right)
    else .push (.assign s.right v d (k-2^d)) (.assignR s.left)

def op_tabulate (w : Params) (xs : Jobs τ) :
    Instr τ .slots :=
  match xs with
  | [] => .ret .nil
  | i::is => .push (.tabulate w is) (.tabulate w i)

def op_bisect (d : Nat) (xs : Jobs τ) :
    Instr τ .halves :=
  match d,xs with
  | 0,_ => .ret ([],xs)
  | _+1,[] => .ret ([],[])
  | d+1,i::is => .push (.bisect d is) (.bisect i)

def op_weave (xs : Jobs τ) (ys : Jobs τ) :
    Instr τ .jobs :=
  match xs,ys with
  | [],ys => .ret ys
  | xs,[] => .ret xs
  | x::xs,y::ys =>
    if before x y then .push (.weave xs (y::ys)) (.cons x)
    else .push (.weave (x::xs) ys) (.cons y)

def op_sort (d : Nat) (xs : Jobs τ) :
    Instr τ .jobs :=
  match d,xs with
  | 0,_ => .ret xs
  | _+1,[] => .ret []
  | _+1,[x] => .ret [x]
  | d+1,x::y::ys =>
    let items := x::y::ys
    .push (.bisect ((items.length+1)/2) items) (.cut d)

def op_map (xs : Jobs τ) :
    Instr τ .tokens :=
  match xs with
  | [] => .ret []
  | i::is => .push (.map is) (.map (finish i))

def op_split (d : Nat) (xs : Toks τ) :
    Instr τ .split :=
  match d,xs with
  | 0,_ => .ret ([],xs)
  | _+1,[] => .ret ([],[])
  | d+1,i::is => .push (.split d is) (.split i)

def op_select (d : Nat) (xs : Toks τ) :
    Instr τ .tree :=
  match d,xs with
  | 0,_ | _+1,[] => .ret .empty
  | d+1,i::is => .push (.split ((i::is).length/2) (i::is)) (.select d)

def op_flatten (t : Tree τ) :
    Instr τ .tokens :=
  match t with
  | .empty => .ret []
  | .node _ x l r => .push (.flatten l) (.flatL x r)

def op_concat (xs : Toks τ) (ys : Toks τ) :
    Instr τ .tokens :=
  match xs with
  | [] => .ret ys
  | i::is => .push (.concat is ys) (.map i)

def op_inject (x : Token τ) (xs : Toks τ) :
    Instr τ .tokens :=
  match xs with
  | [] => .ret [x]
  | y::ys =>
    if x < y then .ret (x::y::ys)
    else .push (.inject x ys) (.map y)

def op_replace (t : Tree τ) (x : Token τ) :
    Instr τ .tree :=
  .push (.flatten t) (.inject x)

def op_insert (x : Token τ) (t : Tree τ) :
    Instr τ .moved :=
  match t with
  | .empty => .ret (.fork x .empty .empty,[])
  | .node n y l r =>
    if x < y then
      if 4*(l.size+1) > 3*(n+1) then .push (.replace t x) .inserted
      else .push (.insert x l) (.insertL y r)
    else
      if 4*(r.size+1) > 3*(n+1) then .push (.replace t x) .inserted
      else .push (.insert x r) (.insertR y l)

def op_retire (t : Tree τ) (path : Path) :
    Instr τ .number :=
  match t,path with
  | .empty,_ => .ret 0
  | .node _ _ l r,[] => .push (.retire l []) (.retire r)
  | .node _ _ l _,true::a => .go (.retire l a)
  | .node _ _ _ r,false::a => .go (.retire r a)

def op_setup (w : Params) (xs : Jobs τ) :
    Instr τ .setup :=
  .push (.sort xs.length xs) (.sorted w xs)

def op_route (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Instr τ .routed :=
  .push (.insert (finish i) t) (.insertedAt w t s i)

def k_assignL (s : Slots τ) (out : Payload τ .slots) :
    Instr τ .slots :=
  .ret (.fork out s)

def k_assignR (s : Slots τ) (out : Payload τ .slots) :
    Instr τ .slots :=
  .ret (.fork s out)

def k_tabulate (w : Params) (i : J τ) (out : Payload τ .slots) :
    Instr τ .slots :=
  .go (.assign out (some i) w.w i.key)

def k_bisect (i : J τ) (out : Payload τ .halves) :
    Instr τ .halves :=
  .ret (i::out.1,out.2)

def k_cut (d : Nat) (out : Payload τ .halves) :
    Instr τ .jobs :=
  .push (.sort d out.1) (.sortL d out.2)

def k_sortL (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .push (.sort d ys) (.sortR out)

def k_sortR (xs : Jobs τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .go (.weave xs out)

def k_map (x : Token τ) (out : Payload τ .tokens) :
    Instr τ .tokens :=
  .ret (x::out)

def k_split (x : Token τ) (out : Payload τ .split) :
    Instr τ .split :=
  .ret (x::out.1,out.2)

def k_select (d : Nat) (out : Payload τ .split) :
    Instr τ .tree :=
  match out.2 with
  | [] => .ret .empty
  | x::ys => .push (.select d out.1) (.selectL d x ys)

def k_selectL (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Instr τ .tree :=
  .push (.select d ys) (.selectR x out)

def k_selectR (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Instr τ .tree :=
  .ret (.fork x l out)

def k_flatL (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Instr τ .tokens :=
  .push (.flatten r) (.flatR out x)

def k_flatR (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Instr τ .tokens :=
  .go (.concat xs (x::out))

def k_inject (x : Token τ) (out : Payload τ .tokens) :
    Instr τ .tree :=
  .push (.inject x out) .replaced

def k_replaced (out : Payload τ .tokens) :
    Instr τ .tree :=
  .go (.select out.length out)

def k_inserted (out : Payload τ .tree) :
    Instr τ .moved :=
  .ret (out,[])

def k_insertL (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Instr τ .moved :=
  .ret (.fork y out.1 r,true::out.2)

def k_insertR (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Instr τ .moved :=
  .ret (.fork y l out.1,false::out.2)

def k_retire (r : Tree τ) (_out : Payload τ .number) :
    Instr τ .number :=
  .go (.retire r [])

def k_sorted (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Instr τ .setup :=
  .push (.map out) (.keys w xs)

def k_keys (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Instr τ .setup :=
  .push (.select xs.length out) (.spatial w xs)

def k_spatial (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Instr τ .setup :=
  .push (.tabulate w xs) (.dictionary out)

def k_dictionary (t : Tree τ) (out : Payload τ .slots) :
    Instr τ .setup :=
  .ret (t,out)

def k_insertedAt (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) :
    Instr τ .routed :=
  .push (.retire t out.2) (.retired w s i out.1 out.2)

def k_retired (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (_out : Payload τ .number) :
    Instr τ .routed :=
  .push (.assign s (some i) w.w i.key) (.assigned t path)

def k_assigned (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Instr τ .routed :=
  .ret (t,path,out)

end Engine
end Interval.Live
