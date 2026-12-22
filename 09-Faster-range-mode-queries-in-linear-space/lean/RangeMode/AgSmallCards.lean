module

public import RangeMode.AgTapeWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

theorem strip_bound (a : Band.Params) (A : List Nat) {j : Nat} (hj : j<a.u) :
    (a.strip j hj).size A≤700*a.W :=
  Nat.le_trans (Nat.le_add_left ..)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))
      (a.strip_space A hj))

theorem strip_extent (a : Band.Params) {j : Nat} (hj : j<a.u) :
    (a.strip j hj).space≤700*a.W := by
  have := strip_bound a [] hj
  unfold Band.Strip.size Band.Strip.main Band.Strip.fixed at this
  omega

theorem catalog_extent (a : Band.Params) {j : Nat} (hj : j<a.u) :
    (a.strip j hj).cat.words≤700*a.W := by
  have := strip_extent a hj
  unfold Band.Strip.space Band.Strip.cells at this
  omega

def smallTable (c : Tint.Catalog) (u : Tint.Family) :=
  pack c.p.smallCap fun i => Tint.tape c.p (c.strip (c.mods u) (u.third i)) (c.salts u)

variable {I : Type} {e : Env I} {a : I → Band.Params} {u : I → Tint.Family}
    {j : I → Nat}

theorem FamilyPlan.capacity (h : FamilyPlan e a j u) :
    Know e (fun i => (h.catalog i).F) := by
  have hl i := Nat.le_of_lt (h.valid i)
  exact (h.cuts h.position hl).mul h.room.two (h.broad (fun i => by
    have := Nat.le_trans (cutsQ _ (hl i)) (a i).QN; omega))

theorem FamilyPlan.smallTable (h : FamilyPlan e a j u) (p : Moduli e a h.mods)
    (hs : Salts e a h.salts) :
    Writes e (fun i => (h.catalog i).Fwords) (fun i => AG.smallTable (h.catalog i) (u i))
      (fun i => surveyWork (a i)) (fun i => 8*(a i).W) := by
  unfold Tint.Catalog.Fwords AG.smallTable
  refine (Writes.times (t:=fun i => (a i).B*(a i).Z^16) h.capacity
    (fun i => Nat.mul_pos (a i).bp (Zpower_pos ..)) ?_).atTime 2 ?_
  · intro J g f k hf hk hi
    exact (h.pull hf).smallCard ((h.filter hf hk hi).unshifted (p.pull hf)) (hs.pull hf)
  intro i
  have hh := card_survey (a i) (cutsQ _ (Nat.le_of_lt (h.valid i))) (by decide : 16≤62)
  change (a i).cuts (j i)*2*_+1≤_
  rw [Nat.mul_comm _ 2,Nat.mul_assoc]; omega

end RangeMode.AG
