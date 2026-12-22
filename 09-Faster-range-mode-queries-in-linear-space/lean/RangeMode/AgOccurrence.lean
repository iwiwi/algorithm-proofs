module

public import RangeMode.AgLeadCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Positions (key ord base)
variable {I : Type} {e : Env I} {A : I → List Nat} {a : I → Band.Params}
  {x y j z : I → Nat} {b : I → Bool}

theorem Flag.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Flag (e.cut (fun i => x i≤y i)) (fun i => b i.val))
    (hr : Flag (e.cut (fun i => y i<x i)) (fun i => b i.val)) : Flag e b :=
  Know.casesLE hx hy hl hr

theorem Dataset.reach (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length)
    (hy : Know e y) (hp : ∀ i, 0<y i)
    (hf : ∀ i, y i≤(A i).count (Positions.key (A i) (j i))) :
    Know e (fun i => Threshold.reach (Positions.key (A i) (j i)) (y i) (A i)) := by
  have hb (i) := Positions.fits (A i) (Positions.key (A i) (j i))
  have ha (i) : base (A i) (Positions.key (A i) (j i))+(y i-1)<(A i).length := by
    have := hb i; have := hp i; have := hf i; omega
  have h := (p.first hj hi).add (hy.sub p.room.one) (p.fits (fun i => by
    have := ha i; omega))
  apply (p.read (by decide : 4≤10) h ha).congr
  intro i
  have h' := (p.book i).pos.atEnd (Positions.key (A i) (j i)) (y i-1) (by
    have := hp i; have := hf i; omega)
  rw [Nat.sub_add_cancel (hp i)] at h'
  exact h'

theorem Dataset.before (p : Dataset e a A) (hj : Know e j) (hi : ∀ i, j i<(A i).length)
    (hy : Know e y) (hp : ∀ i, 0<y i) (hz : Know e z) (hb : ∀ i, z i≤(A i).length) :
    Flag e (fun i => decide (((A i).take (z i)).count (Positions.key (A i) (j i)) < y i)) := by
  apply Flag.casesLE hy (p.count hj hi)
  · have hh := p.pull (e.on_refines (Subtype.val (p:=fun i =>
      y i≤(A i).count (Positions.key (A i) (j i)))))
    have ht := hh.reach (hj.cut _) (fun _ => hi _) (hy.cut _) (fun _ => hp _)
      (fun i => i.property)
    apply (Flag.lt hh.room (hz.cut _) ht).congr
    intro i
    simp only [decide_eq_decide]
    rw [←Nat.not_le,←Nat.not_le,Threshold.reach_spec (hb i.val)]
  apply (Flag.eq (p.room.cut _) (hy.cut _) (hy.cut _)).congr
  intro i
  have ht := Nat.lt_of_le_of_lt ((List.take_sublist (z i.val) (A i.val)).count_le
    (Positions.key (A i.val) (j i.val))) i.property
  simp [ht]

theorem Dataset.prefixCount (p : Dataset e a A)
    (hj : Know e j) (hi : ∀ i, j i<(A i).length)
    (hz : Know e z) :
    Eval e (fun i => ((A i).take (z i)).count (Positions.key (A i) (j i))) (fun i => (a i).L+1) := by
  apply binary p.room p.L (p.word (fun i => within (by have := large (a i); omega)))
    (fun i => Nat.le_trans ((List.take_sublist ..).count_le _)
      (Nat.le_trans List.count_le_length (Nat.le_of_lt (link_small (p.link i)))))
  intro J g f y hf hy hp
  have hh := p.pull hf
  apply (hh.before (hj.pull hf) (fun _ => hi _) hy hp
    ((hz.pull hf).min hh.n) (fun _ => Nat.min_le_right ..)).congr
  intro i
  by_cases h : z (f i) ≤ (A (f i)).length
  · simp only [Nat.min_eq_left h]
  have ht := Nat.le_of_not_ge h
  simp only [Nat.min_eq_right ht,List.take_length,List.take_of_length_le ht]

end RangeMode.AG
