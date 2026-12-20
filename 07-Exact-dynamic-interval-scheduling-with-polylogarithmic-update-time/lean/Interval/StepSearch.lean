module

public import Interval.StepRopes

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def locatePair (h : Heap τ) (p q : Ptr τ) (x : Point τ) : Req τ .maybe :=
  .locate h x (h.length+1) (if x.lt (Phys.limit h p) then p else q)

def view (h : Heap τ) (u : Window τ) (x : Point τ) : Req τ .value :=
  .observe h u.table.full u.starts x

def pickSide (h : Heap τ) (p : Ptr τ) (n : Nat) (z : Point τ) : Instr τ .choice :=
  .push (.inverse h n z (h.length+1) p .bot) .splitOn

def op_point (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Instr τ .tag :=
  match n with
  | 0 => .ret (Phys.edge h p)
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret v
    | .node _ _ _ k l r =>
      if x.lt k then .go (.point h x n l) else .go (.point h x n r)

def op_inverse (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Instr τ .key :=
  match n with
  | 0 => .ret (if k = 0 ∧ a.lt z then z else a)
  | n+1 =>
    match Phys.peek h p with
    | .run none => .ret (if k = 0 ∧ a.lt z then z else a)
    | .run (some _) => .ret a
    | .node _ _ _ y l r =>
      if Rope.past k z ((Phys.edge h l).getD ⟨0,y.prev⟩) then .go (.inverse h k z n l a)
      else .go (.inverse h k z n r y)

def op_suffix (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Instr τ .tag :=
  match n with
  | 0 => .ret (Rope.pick (Phys.edge h p) a)
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret (Rope.pick v a)
    | .node _ _ _ k l r =>
      if x.lt k then .go (.suffix h x n l (Rope.pick (Phys.sample h r) a))
      else .go (.suffix h x n r a)

def op_prefixPart (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Instr τ .tag :=
  match n with
  | 0 => .ret (Rope.pick a (Phys.edge h p))
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret (Rope.pick a v)
    | .node _ _ _ k l r =>
      if x.lt k then .go (.prefixPart h x n l a)
      else .go (.prefixPart h x n r (Rope.pick a (Phys.sample h l)))

def op_span (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Instr τ .tag :=
  match n with
  | 0 => .ret (Phys.edge h p)
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret v
    | .node _ _ _ k l r =>
      if y.lt k then .go (.span h x y n l)
      else if x.lt k then .push (.suffix h x n l none) (.suffix h y n r)
      else .go (.span h x y n r)

def op_locate (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Instr τ .maybe :=
  match n with
  | 0 => .ret none
  | n+1 =>
    match Phys.peekD h p with
    | .blank => .ret none
    | .job y t => .ret (if x.lt y then some t else none)
    | .node _ _ l r =>
      if x.lt (Phys.limit h l) then .go (.locate h x n l)
      else .go (.locate h x n r)

def op_earlier (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Instr τ .key :=
  match n with
  | 0 => .ret a
  | n+1 =>
    match Phys.peekD h p with
    | .blank => .ret (later a .bot)
    | .job x t => .ret (later a (if t.lt y then x else .bot))
    | .node _ k l r =>
      if k.lt y then .go (.earlier h y n r (later a (Phys.limit h l)))
      else .go (.earlier h y n l a)

def op_tall (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Instr τ .flag :=
  .push (locatePair h p q .bot) (.firstHit h p q)

def op_observe (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Instr τ .value :=
  .push (.point h x (h.length+1) t) (.atPoint h s x)

def op_seek (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Instr τ .key :=
  if 2 ≤ k then .go (.inverse h k z (h.length+1) u.table.full .bot)
  else .push (.inverse h 1 .bot (h.length+1) u.table.full .bot) (.threshold h u.starts k z)

def op_ask (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Instr τ .maybe :=
  if i.count = 0 then .ret none
  else if i.count = 1 then .push (.locate h i.last (h.length+1) u.ends) (.filter j.last)
  else .push (.span h a b (h.length+1) u.table.mask) .last

def op_probe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Instr τ .maybe :=
  .push (view h u a) (.probeFirst h u v a b)

def op_both (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Instr τ .key :=
  .push (.seek h v (k-c) z) (.both h u c)

def op_joinTest (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Instr τ .choice :=
  .push (view h u a) (.joinL h u v a b)

def op_changeTest (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Instr τ .choice :=
  .push (.point h a (h.length+1) old) (.changeL h u v old y a b)


def k_suffix (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .tag) :
    Instr τ .tag :=
  .push (.prefixPart h y n p none) (.pick out)

def k_pick (v : Tag τ) (out : Payload τ .tag) :
    Instr τ .tag :=
  .ret (Rope.pick v out)

def k_firstHit (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .maybe) :
    Instr τ .flag :=
  match out with
  | none => .ret false
  | some x => .push (locatePair h p q x) .isSome

def k_isSome (out : Payload τ .maybe) :
    Instr τ .flag :=
  .ret out.isSome

def k_atPoint (h : Heap τ) (s : Ptr τ) (x : Point τ) (out : Payload τ .tag) :
    Instr τ .value :=
  match out with
  | some v => .ret v
  | none => .push (.locate h x (h.length+1) s) (.atJob x)

def k_atJob (x : Point τ) (out : Payload τ .maybe) :
    Instr τ .value :=
  match out with
  | none => .ret ⟨0,x⟩
  | some y => .ret ⟨1,y⟩

def k_threshold (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (out : Payload τ .key) :
    Instr τ .key :=
  if k = 0 then .ret (later out (later (Phys.limit h s) z))
  else .push (.earlier h z (h.length+1) s .bot) (.later out)

def k_later (a : Point τ) (out : Payload τ .key) :
    Instr τ .key :=
  .ret (later a out)

def k_filter (k : Point τ) (out : Payload τ .maybe) :
    Instr τ .maybe :=
  .ret (out.filter (fun t => !(k.lt t)))

def k_last (out : Payload τ .tag) :
    Instr τ .maybe :=
  .ret (out.map Value.last)

def k_probeFirst (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Instr τ .maybe :=
  .push (view h u b) (.probeSecond h u v a b out)

def k_probeSecond (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (out : Payload τ .value) :
    Instr τ .maybe :=
  .push (.ask h u a b i out) (.probeHit h v i.last out.last)

def k_probeHit (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .maybe) :
    Instr τ .maybe :=
  match out with
  | some k => .push (view h v k) .probeValue
  | none => .push (view h v x) (.probeL h v x y)

def k_probeValue (out : Payload τ .value) :
    Instr τ .maybe :=
  .ret (some out.last)

def k_probeL (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .value) :
    Instr τ .maybe :=
  .push (view h v y) (.probeR h v x y out)

def k_probeR (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (out : Payload τ .value) :
    Instr τ .maybe :=
  .go (.ask h v x y i out)

def k_both (h : Heap τ) (u : Window τ) (c : Nat) (out : Payload τ .key) :
    Instr τ .key :=
  .go (.seek h u c out)

def k_joinL (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Instr τ .choice :=
  .push (view h u b) (.joinR h u v a b out)

def k_joinR (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .value) :
    Instr τ .choice :=
  if l.count ≠ out.count then .push (.seek h u out.count .bot) .splitOn
  else .push (view h v l.last) (.joinX h u v a b l out)

def k_joinX (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (out : Payload τ .value) :
    Instr τ .choice :=
  .push (view h v r.last) (.joinY h u v a b l r out)

def k_joinY (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (out : Payload τ .value) :
    Instr τ .choice :=
  let s := p.add l.count
  let t := out.add r.count
  if s.count ≠ t.count then .push (.both h u v l.count t.count .bot) .splitOn
  else if s.count < 2 then .ret (.use .clear)
  else .push (.probe h u v a b) (.joinHit h u v l.count s t)

def k_joinHit (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (out : Payload τ .maybe) :
    Instr τ .choice :=
  match out with
  | none => .ret (.use .clear)
  | some y =>
    if s.last = t.last then .ret (.use (.paint s))
    else .push (.both h u v c s.count (Tick.crossPoint s y)) .splitOn

def k_splitOn (out : Payload τ .key) :
    Instr τ .choice :=
  .ret (.cut out)

def k_changeL (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (out : Payload τ .tag) :
    Instr τ .choice :=
  .push (.point h b (h.length+1) old) (.changeR h u v old y a b (out.getD ⟨0,a⟩))

def k_changeR (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .tag) :
    Instr τ .choice :=
  let r := out.getD ⟨0,b⟩
  if l.count < 2 then .ret (.use .clear)
  else if r.count < 2 then pickSide h old 1 .bot
  else if l.count ≠ r.count then pickSide h old r.count .bot
  else if ¬y.lt l.last = true ∧ ¬r.last.lt y = true then
    if l.last = r.last then .go (.joinTest h u v a b)
    else pickSide h old l.count (Tick.crossPoint l y)
  else .ret (.use .keep)

end Engine
end Interval.Live
