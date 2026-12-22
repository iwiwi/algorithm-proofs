module

public import RangeMode.AgPatternIndex

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

theorem desk_time (a : Band.Params) : a.G*(a.G*(4*3))*edgeWork a 21≤surveyWork a := by
  have hh : 4*3*a.Z^21≤a.Z^22 := by
    rw [Nat.pow_succ' (n:=21)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide) a.wide)
  apply Nat.le_trans _ (survey_graph a (by decide : 22≤62))
  apply Nat.le_trans _ (Nat.mul_le_mul_left (graphTime a) hh)
  unfold graphTime pairCount edgeWork; exact Nat.le_of_eq (by ac_rfl)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y j s : I → Nat}

theorem IndexedGrid.ticket (h : IndexedGrid e a A z)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hj : Know e j) :
    Prints e (fun _ => 3) (fun i => (z i).grid.ticket ((a i).common.P (A i)) (x i) (y i) (j i))
      (fun i => edgeWork (a i) 21) s := by
  have ha := Writes.single h.room (h.address true hx hi hy hl hj) (s:=s)
  have hb := Writes.single h.room (h.address false hx hi hy hl hj) (s:=s)
  have hc := Writes.single h.room (h.seed hx hi hy hl hj) (s:=s)
  apply (((ha.join hb).join hc).mono
    (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0<3))).congr
  intro i k hk
  change k<3 at hk
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> rfl

theorem IndexedGrid.desk (h : IndexedGrid e a A z) :
    Writes e (fun i => (z i).grid.room) (fun i => (z i).grid.desk ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) s := by
  apply Writes.mono (t:=fun i => (a i).G*((a i).G*(4*3))*edgeWork (a i) 21) _
    (fun _ => desk_time _)
  unfold Twin.Grid.desk
  apply Prints.grid (t:=fun i => edgeWork (a i) 21) h.G
    (fun i => Nat.mul_pos (a i).gp (by decide : 0<4*3)) (fun _ => edge_pos _ _)
  intro J g f x hf hx hi
  apply Prints.grid (m:=fun _ => 4*3) (h.G.pull hf) (fun _ => by dsimp; decide) (fun _ => edge_pos _ _)
  intro K l u y hu hy hl
  apply Prints.grid (m:=fun _ => 3) ((h.lit 4 (by decide)).pull (hf.trans hu))
    (fun _ => by decide) (fun _ => edge_pos _ _)
  intro L p w j hw hj _
  have hh := hu.trans hw
  exact (h.pull (hf.trans hh)).ticket (hx.pull hh) (fun _ => hi _)
    (hy.pull hw) (fun _ => hl _) hj

end RangeMode.AG
