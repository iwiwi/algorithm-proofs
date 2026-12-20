module

public import Interval.PhysLocator

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open Direct.Rope
variable {τ : Domain}

namespace Phys

structure Window (τ : Domain) where
  table : Two τ
  starts : Ptr τ
  ends : Ptr τ

structure WindowRep (h : Heap τ) (p : Window τ) (u : Face τ) : Prop where
  table : TwoRep h p.table u.table
  starts : NamesD h p.starts u.starts
  ends : NamesD h p.ends u.ends

variable {h : Heap τ} {p q : Ptr τ} {t : Rope τ} {s : Locator τ}
  {w z : Window τ} {u v : Face τ}

def observe (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) : Proc (Value τ) :=
  let p := point h x (h.length+1) t
  match p.value with
  | some v => ⟨v,p.code⟩
  | none =>
    let q := locate h x (h.length+1) s
    let v := match q.value with
      | none => ⟨0,x⟩
      | some y => (⟨1,y⟩ : Value τ)
    ⟨v,p.code ⋄ q.code⟩

theorem observe_eq (ord : RAM.Ordered h) (r : NamesR h p t) (d : NamesD h q s) (x : Point τ) :
    observe h p q x = Eval.observe t s x := by
  simp only [observe,Eval.observe,point_eq ord r (ample r) _,locate_eq ord d (ample d) _]
  cases (Eval.point x t).value <;> rfl

def inspectFace (h : Heap τ) (u : Window τ) (x : Point τ) := observe h u.table.full u.starts x

theorem inspectFace_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (x : Point τ) :
    inspectFace h w x = Eval.inspectFace u x := by
  simp only [inspectFace,Eval.inspectFace,observe_eq ord r.table.full r.starts _]

def tail (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) : Proc (Point τ) :=
  if k = 0 then output (later (limit h s) z) else earlier h z (h.length+1) s .bot

theorem tail_eq (ord : RAM.Ordered h) (d : NamesD h q s) (k : Nat) (x : Point τ) :
    tail h q k x = Eval.tail s k x := by
  simp only [tail,Eval.tail,limit_eq d,earlier_eq ord d (ample d) _ _]

def seekFace (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) : Proc (Point τ) :=
  if 2 ≤ k then inverse h k z (h.length+1) u.table.full .bot
  else
    let a := inverse h 1 .bot (h.length+1) u.table.full .bot
    let b := tail h u.starts k z
    ⟨later a.value b.value,a.code ⋄ b.code⟩

theorem seekFace_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (k : Nat) (x : Point τ) :
    seekFace h w k x = Eval.seekFace u k x := by
  simp only [seekFace,Eval.seekFace,inverse_eq ord r.table.full (ample r.table.full) _ _ _,tail_eq ord r.starts _ _]

def ask (h : Heap τ) (u : Window τ) (a b : Point τ) (i j : Value τ) : Proc (Option (Point τ)) :=
  if i.count = 0 then output none
  else if i.count = 1 then
    let p := locate h i.last (h.length+1) u.ends
    ⟨p.value.filter (fun k => !(j.last.lt k)),.visit ⋄ p.code⟩
  else
    let p := span h a b (h.length+1) u.table.mask
    ⟨p.value.map Value.last,.visit ⋄ p.code⟩

theorem ask_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (a b : Point τ) (i j : Value τ) :
    ask h w a b i j = Eval.ask u a b i j := by
  simp only [ask,Eval.ask,locate_eq ord r.ends (ample r.ends) _,span_eq ord r.table.mask (ample r.table.mask) _ _]

def probing (h : Heap τ) (u v : Window τ) (a b : Point τ) : Proc (Option (Point τ)) :=
  let i := inspectFace h u a
  let j := inspectFace h u b
  let k := ask h u a b i.value j.value
  let front := Trace.visit ⋄ i.code ⋄ j.code ⋄ k.code
  match k.value with
  | some y =>
    let r := inspectFace h v y
    ⟨some r.value.last,front ⋄ r.code⟩
  | none =>
    let x := i.value.last
    let y := j.value.last
    let s := inspectFace h v x
    let t := inspectFace h v y
    let r := ask h v x y s.value t.value
    ⟨r.value,front ⋄ s.code ⋄ t.code ⋄ r.code⟩

theorem probing_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (d : WindowRep h z v) (a b : Point τ) :
    probing h w z a b = Eval.probing u v a b := by
  simp only [probing,Eval.probing,inspectFace_eq ord r _,inspectFace_eq ord d _,ask_eq ord r _ _ _ _,ask_eq ord d _ _ _ _]
  cases (Eval.ask u a b (Eval.inspectFace u a).value (Eval.inspectFace u b).value).value <;> rfl

def both (h : Heap τ) (u v : Window τ) (c k : Nat) (z : Point τ) : Proc (Point τ) :=
  let r := seekFace h v (k-c) z
  let l := seekFace h u c r.value
  ⟨l.value,.visit ⋄ r.code ⋄ l.code⟩

theorem both_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (d : WindowRep h z v) (c k : Nat) (x : Point τ) :
    both h w z c k x = Eval.both u v c k x := by
  simp only [both,Eval.both,seekFace_eq ord r _ _,seekFace_eq ord d _ _]

def plain (h : Heap τ) (t : Ptr τ) (z : Point τ) : Proc (Value τ) :=
  let p := point h z (h.length+1) t
  ⟨p.value.getD ⟨0,z⟩,p.code⟩

theorem plain_eq (ord : RAM.Ordered h) (r : NamesR h p t) (x : Point τ) :
    plain h p x = Eval.plain t x := by
  simp only [plain,Eval.plain,point_eq ord r (ample r) _]


def combining (h : Heap τ) (u v : Window τ) : Decider τ := fun a b =>
  afterTwo (inspectFace h u a) (inspectFace h u b) fun l r =>
    if l.count ≠ r.count then splitOn (seekFace h u r.count .bot)
    else afterTwo (inspectFace h v l.last) (inspectFace h v r.last) fun p q =>
      let s := p.add l.count
      let t := q.add r.count
      if s.count ≠ t.count then splitOn (both h u v l.count t.count .bot)
      else if s.count < 2 then now (.use .clear)
      else afterOne (probing h u v a b) fun hit =>
        match hit with
        | none => now (.use .clear)
        | some hitAt =>
          if s.last = t.last then now (.use (.paint s))
          else splitOn (both h u v l.count s.count (Tick.crossPoint s hitAt))

theorem combining_eq (ord : RAM.Ordered h) (r : WindowRep h w u) (d : WindowRep h z v) :
    combining h w z = Eval.combining u v := by
  funext a b
  simp only [combining,Eval.combining,inspectFace_eq ord r _,inspectFace_eq ord d _,
    both_eq ord r d _ _ _,seekFace_eq ord r _ _,probing_eq ord r d _ _]
  rfl

def changing (h : Heap τ) (old : Ptr τ) (y : Point τ) (fresh : Decider τ) : Decider τ := fun a b =>
  afterTwo (plain h old a) (plain h old b) fun l r =>
    if l.count < 2 then now (.use .clear)
    else if r.count < 2 then splitOn (inverse h 1 .bot (h.length+1) old .bot)
    else if l.count ≠ r.count then splitOn (inverse h r.count .bot (h.length+1) old .bot)
    else if ¬y.lt l.last = true ∧ ¬r.last.lt y = true then
      if l.last = r.last then fresh a b
      else splitOn (inverse h l.count (Tick.crossPoint l y) (h.length+1) old .bot)
    else now (.use .keep)

theorem changing_eq (ord : RAM.Ordered h) (r : NamesR h p t) (y : Point τ) (f : Decider τ) :
    changing h p y f = Eval.changing t y f := by
  funext a b
  simp only [changing,Eval.changing,plain_eq ord r _,inverse_eq ord r (ample r) _ _ _]

end Phys
end Interval.Live
