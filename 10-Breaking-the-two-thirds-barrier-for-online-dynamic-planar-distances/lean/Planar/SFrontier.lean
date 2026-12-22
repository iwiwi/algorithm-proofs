module
public import Planar.SCollect

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

structure CutPlan where
  b : Board
  k : Phase
  d : Nat
  t : Nat
  pos : 0 < t

namespace CutPlan
variable (u : CutPlan)

def done := fits u.b.p u.d u.t
def rank := fuel u.b.p u.k
noncomputable def test := decide (¬u.done)
noncomputable def step (h : ¬u.done) := u.b.split (volume_large u.pos h) u.k
noncomputable def child (h : ¬u.done) (j : Bool) : CutPlan :=
  ⟨u.b.sub ((u.step h).bond j),QPiece.next u.k,u.d,u.t,u.pos⟩

theorem decrease (h : ¬u.done) (j : Bool) : (u.child h j).rank < u.rank :=
  QPiece.decrease (Nat.le_of_lt (split_min u.pos h)) (u.step h) j

noncomputable def make (u : CutPlan) : Batch u.b :=
  if h : u.done then Batch.single u.b
  else Batch.join (u.step h) ((u.child h false).make) ((u.child h true).make)
termination_by u.rank
decreasing_by all_goals exact u.decrease h _

theorem stop (h : u.done) : u.make = Batch.single u.b := by rw [make,dite_eq_left h]

theorem more (h : ¬u.done) : u.make =
    Batch.join (u.step h) ((u.child h false).make) ((u.child h true).make) := by
  rw [make,dite_eq_right h]

structure Valid (q : Batch u.b) : Prop where
  witness : ∃ t : Frontier u.d u.t u.b.p u.k, q.C = t.pack
  size : q.C.len ≤ 2^u.rank
  keys : ∀ i, q.ids.key i < 2^u.rank

theorem valid (u : CutPlan) : u.Valid u.make := by
  by_cases h : u.done
  · rw [u.stop h]
    exact ⟨⟨.stop h,rfl⟩,Nat.two_pow_pos _,fun x => Nat.lt_of_lt_of_le
      (show (Batch.single u.b).ids.key x < 1 from x.isLt) (Nat.two_pow_pos _)⟩
  · have l := (u.child h false).valid
    have r := (u.child h true).valid
    have a (j : Bool) : 2^((u.child h j).rank) ≤ 2^(u.rank-1) :=
      Nat.pow_le_pow_right (by decide) (by have := u.decrease h j;omega)
    have eq : 2^u.rank = 2^(u.rank-1)*2 := by
      rw [←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := u.decrease h false;omega)]
    rw [u.more h]
    refine ⟨?_,?_,?_⟩
    · obtain ⟨t,ht⟩ := l.witness
      obtain ⟨v,hv⟩ := r.witness
      refine ⟨.branch h (u.step h) t v,?_⟩
      change Division.merge (u.step h) (u.child h false).make.C (u.child h true).make.C =
        Division.merge _ t.pack v.pack
      rw [ht,hv]
    · rw [eq,Nat.mul_two]
      exact Nat.add_le_add (Nat.le_trans l.size (a false)) (Nat.le_trans r.size (a true))
    · rintro (i|i)
      · change 2*(u.child h false).make.ids.key i < 2^u.rank
        have := Nat.lt_of_lt_of_le (l.keys i) (a false)
        omega
      · change 2*(u.child h true).make.ids.key i+1 < 2^u.rank
        have := Nat.lt_of_lt_of_le (r.keys i) (a true)
        omega
termination_by u.rank
decreasing_by all_goals exact u.decrease h _

noncomputable def input := pair u.b.store (pair (nat (stage u.k)) (pair (nat u.d) (nat u.t)))

theorem limit : 2^u.rank ≤ ((u.b.p.h+1)*512)^128 := by
  have m := Nat.pow_le_pow_right (by decide : 0 < 2) (fuel_le u.b.p u.k)
  apply Nat.le_trans m
  rw [height,Nat.mul_comm, Nat.pow_mul,Nat.pow_add]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul _ (Nat.le_refl (2^9))
  by_cases g : u.b.p.h = 0
  · rw [g,Nat.log2_zero];decide
  exact Nat.le_trans (Nat.log2_self_le g) (Nat.le_succ _)

end CutPlan
end Planar.SCPU
