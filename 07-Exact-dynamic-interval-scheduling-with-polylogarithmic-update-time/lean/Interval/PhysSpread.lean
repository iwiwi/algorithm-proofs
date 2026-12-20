module

public import Interval.PhysSeam

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

structure Two (τ : Domain) where
  mask : Ptr τ
  full : Ptr τ

structure TwoRep (h : Heap τ) (p : Two τ) (l : Table τ) : Prop where
  mask : NamesR h p.mask l.mask
  full : NamesR h p.full l.full

variable {B d n : Nat} {h g : Heap τ} {p q : Two τ} {l r : Table τ}
  {k : Point τ} {v : Value τ}

theorem TwoRep.lift (a : TwoRep h p l) (u : Grows B h g n) : TwoRep g p l :=
  ⟨u.lift a.mask,u.lift a.full⟩

def dyeL (h : Heap τ) (p : Two τ) (v : Value τ) : Op τ (Ptr τ) :=
  let m := edgePoint h true h.length p.full
  match m.value with
  | none => ⟨h,.flat (some v),call m.code⟩
  | some k =>
    let a := cutL h k h.length p.mask
    let r := merging a.mem k a.value (.flat (some v))
    mark r (call (m.code ⋄ a.code ⋄ r.code))

theorem dyeL_ok (ok : Clean B h) (le : d ≤ B) (a : TwoRep h p l) (b : Data d l)
    (x : Stored d v) : Drawn B d h (dyeL h p v) (Eval.dyeL l v) := by
  simp only [dyeL,Eval.dyeL,edgePoint_eq ok.order a.full (enough a.full)]
  cases e : (Eval.edgePoint true l.full).value with
  | none => exact ⟨ok.id _,.flat _,.run x,rfl⟩
  | some z =>
    have key := b.full.border true z ((Eval.edgePoint_ok true l.full).eq.symm.trans e)
    have c := cutL_ok ok le z a.mask b.mask (enough a.mask)
    have u := merging_ok c.grow.clean le key c.root (.flat (some v)) c.page (.run x)
    exact ⟨(c.grow.add u.grow).le (by simp only [call_time,Trace.time]; omega),
      u.root,u.page,by simp only [mark,c.code,u.code]⟩

def dyeR (h : Heap τ) (p : Two τ) (v : Value τ) : Op τ (Ptr τ) :=
  let m := edgePoint h false h.length p.full
  match m.value with
  | none => ⟨h,.flat (some v),call m.code⟩
  | some k =>
    let a := cutR h k h.length p.mask
    let r := merging a.mem k (.flat (some v)) a.value
    mark r (call (m.code ⋄ a.code ⋄ r.code))

theorem dyeR_ok (ok : Clean B h) (le : d ≤ B) (a : TwoRep h p l) (b : Data d l)
    (x : Stored d v) : Drawn B d h (dyeR h p v) (Eval.dyeR l v) := by
  simp only [dyeR,Eval.dyeR,edgePoint_eq ok.order a.full (enough a.full)]
  cases e : (Eval.edgePoint false l.full).value with
  | none => exact ⟨ok.id _,.flat _,.run x,rfl⟩
  | some z =>
    have key := b.full.border false z ((Eval.edgePoint_ok false l.full).eq.symm.trans e)
    have c := cutR_ok ok le z a.mask b.mask (enough a.mask)
    have u := merging_ok c.grow.clean le key (.flat (some v)) c.root (.run x) c.page
    exact ⟨(c.grow.add u.grow).le (by simp only [call_time,Trace.time]; omega),
      u.root,u.page,by simp only [mark,c.code,u.code]⟩

def spreading (h : Heap τ) (k : Point τ) (p q : Two τ) (v : Value τ) : Op τ (Ptr τ) :=
  let a := dyeL h p v
  let b := dyeR a.mem q v
  let r := merging b.mem k a.value b.value
  mark r (call (a.code ⋄ b.code ⋄ r.code))

theorem spreading_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : TwoRep h p l) (b : TwoRep h q r) (s : Data d l) (t : Data d r)
    (x : Stored d v) : Drawn B d h (spreading h k p q v) (Eval.spreading k l r v) := by
  have left := dyeL_ok ok le a s x
  have right := dyeR_ok left.grow.clean le (b.lift left.grow) t x
  have z := merging_ok right.grow.clean le key (right.grow.lift left.root)
    right.root left.page right.page
  simp only [spreading,Eval.spreading]
  exact ⟨((left.grow.add right.grow).add z.grow).le (by simp only [call_time,Trace.time]; omega),
    z.root,z.page,by simp only [mark,left.code,right.code,z.code]⟩

end Phys
end Interval.Live
