module

public import Interval.PhysSpread

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

variable {B d n : Nat} {h g : Heap τ} {p q : Two τ} {l r : Table τ}
  {k : Point τ} {v : Value τ}

def masking (h : Heap τ) (k : Point τ) (p q : Two τ) : Op τ (Ptr τ) :=
  let u := firstTag h h.length q.full
  let v := firstTag h h.length q.mask
  let selected := if sameTag (edge h p.full) u.value then
      Rope.pick (edge h p.mask) v.value else none
  let z := match selected with
    | none => merging h k p.mask q.mask
    | some x => spreading h k p q x
  mark z (call (u.code ⋄ v.code ⋄ z.code))

theorem masking_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : TwoRep h p l) (b : TwoRep h q r) (s : Data d l) (t : Data d r) :
    Drawn B d h (masking h k p q) (Eval.masking k l r) := by
  let pos := if sameTag l.full.edge (Eval.firstTag r.full).value then
    Rope.pick l.mask.edge (Eval.firstTag r.mask).value else none
  have bounded : Mark d pos := by
    unfold pos
    split
    · rw [(Eval.firstTag_ok r.mask).eq]
      exact s.mask.edge.pick t.mask.front
    · trivial
  simp only [masking,Eval.masking,edge_eq a.full,edge_eq a.mask,
    firstTag_eq ok.order b.full (enough b.full),firstTag_eq ok.order b.mask (enough b.mask)]
  cases e : pos with
  | none =>
    unfold pos at e
    simp only [e]
    have z := merging_ok ok le key a.mask b.mask s.mask t.mask
    exact ⟨z.grow.le (by simp only [call_time,Trace.time]; omega),
      z.root,z.page,by simp only [mark,z.code]⟩
  | some v =>
    rw [e] at bounded
    unfold pos at e
    simp only [e]
    have z := spreading_ok ok le key a b s t (show Stored d v from bounded)
    exact ⟨z.grow.le (by simp only [call_time,Trace.time]; omega),
      z.root,z.page,by simp only [mark,z.code]⟩

structure Panel (B d : Nat) (h : Heap τ) (z : Op τ (Two τ)) (e : Proc (Table τ)) : Prop where
  grow : Grows B h z.mem (3*e.code.time)
  root : TwoRep z.mem z.value e.value
  page : Data d e.value
  code : z.code = e.code

def fusing (h : Heap τ) (k : Point τ) (p q : Two τ) : Op τ (Two τ) :=
  let a := merging h k p.full q.full
  let b := masking a.mem k p q
  ⟨b.mem,⟨b.value,a.value⟩,call (a.code ⋄ b.code)⟩

theorem fusing_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : TwoRep h p l) (b : TwoRep h q r) (s : Data d l) (t : Data d r) :
    Panel B d h (fusing h k p q) (Eval.fusing k l r) := by
  have u := merging_ok ok le key a.full b.full s.full t.full
  have y := masking_ok u.grow.clean le key (a.lift u.grow) (b.lift u.grow) s t
  simp only [fusing,Eval.fusing]
  exact ⟨(u.grow.add y.grow).le (by simp only [call_time,Trace.time]; omega),
    ⟨y.root,y.grow.lift u.root⟩,⟨y.page,u.page⟩,by rw [u.code,y.code]⟩

end Phys
end Interval.Live
