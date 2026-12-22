module
public import Reach.RegisterAll

@[expose] public section

/-! Sum over components with the same radius and height limit.
The total number of leaves is bounded by the one global pool. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}
open Model

def price := factorBytes 31+2

theorem save_cost {v : g.c.Tree} {d : g.c.Alloc} {y : g.c.Saved v d}
    (m : loaded N B g v d y) :
    y.info.payload+y.info.nodes ≤ price*scale (6*n) 3 * (allDarts g.c.L).length := by
  have h : y.info.height + 1 ≤ 31*scale (6*n) 1 := by rw [m.1.1]; exact m.2.1
  have e := (counts g.c.plane g.c.regular).1
  have k := y.info.space
  have a := scale_mul h (rate_scale (n:=6*n) (w:=arena (6*n)) (Nat.le_refl _))
  rw [rails_size,← Nat.mul_assoc (y.info.height+1)] at k
  have f : y.info.payload ≤ factorBytes 31*scale (6*n) 3 * (allDarts g.c.L).length := by
    have t := Nat.le_trans k (Nat.mul_le_mul a (show 2*(3*g.c.edges.length) ≤
      12*(allDarts g.c.L).length by omega))
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    unfold factorBytes
    rw [← Nat.mul_assoc, Nat.mul_right_comm (31*60025)]
  have v := m.1.2.1
  have u : 1 ≤ scale (6*n) 3 := Nat.pow_pos (by unfold logScale; omega)
  have r := Nat.mul_le_mul_right (allDarts g.c.L).length u
  rw [all_length] at r f ⊢
  rw [price,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

namespace Collection
variable (r : Collection N B o G old bank pay work time)
include r

theorem memory : pay ≤ price*scale (6*n) 3 * (namesOf G).length := by
  induction r with
  | empty => exact Nat.zero_le _
  | @add g G v d l _ _ _ _ _ _ _ m _ _ ih =>
    rw [namesOf,List.flatMap_cons,List.length_append,List.length_map,Nat.mul_add]
    exact Nat.add_le_add (save_cost m) ih

theorem total : work ≤ time ∧ time ≤ work+G.length ∧ time ≤ 6*pay := by
  induction r with
  | empty => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | add l m v _ ih =>
    have := payment v
    rw [List.length_cons]
    omega

theorem space (d : Draw p N s G) (u : Universe U) (size : U.length ≤ 6*n) :
    bound n 1 1 (price*4^3*6) 3 pay := by
  classical
  have nd := ports_once d.disjoint d.atGroup
  have t := Same.smaller nd (show namesOf G ⊆ U from fun {_} _ => u.all _)
  apply rescale (Nat.le_refl (6*n)) (by decide)
  unfold Model.bound
  simp only [Nat.pow_one]
  exact Nat.le_trans r.memory (Nat.mul_le_mul_left _ (by omega))

end Collection
end Reach.Pairs
