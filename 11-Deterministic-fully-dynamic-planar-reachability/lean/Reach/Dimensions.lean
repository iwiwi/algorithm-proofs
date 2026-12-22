module
public import Reach.Instantiate
public import Reach.Cost

@[expose] public section

/-! Express all widths and height charges using just the number
of vertices of the pre-subdivision support. -/
namespace Reach.Thirds
open Flux Tape Contours Cost Model
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E} {U : List V} {D : List F}

omit [DecidableEq E] [DecidableEq F] in
theorem star_size (p : Ends V E) (v : V) (L : List E) :
    ((allDarts L).filter (fun x => decide (site p x = v))).length =
      (star p v L).length := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    by_cases a : (p e).1 = v <;> by_cases b : (p e).2 = v <;>
      simp [allDarts,star,site,a,b] at ih ⊢ <;> omega

omit [DecidableEq F] in
theorem cubic_size (u : Universe U) (nd : L.Nodup) (sub : Cubic p L) :
    2*L.length ≤ 3*U.length := by
  let localStar := fun v => (allDarts L).filter (fun x => decide (site p x = v))
  have small : (U.flatMap localStar).length ≤ 3*U.length :=
    flat_bound U _ _ (fun v _ => Nat.le_trans (Nat.le_of_eq (star_size p v L)) (sub v))
  rw [← all_length]
  apply Nat.le_trans _ small
  apply Same.smaller (darts_unique nd)
  intro x m
  exact List.mem_flatMap.mpr ⟨site p x,u.all _,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩⟩

theorem counts (s : Sphere p d L U D) (sub : Cubic p L) :
    L.length ≤ 2*U.length ∧ D.length ≤ 2*(U.length + 2) := by
  have := cubic_size s.vertices s.labels sub
  have := s.euler
  omega

theorem thin {f n : Nat} (size : f ≤ 2*(n+2)) :
    initialWidth f (radius n) ≤ 13*radius n := by
  have h := (square n).1
  rw [Nat.pow_two] at h
  have pos := radius_pos n
  have d : f / radius n ≤ 2 * radius n := by
    have g := Nat.div_mul_le_self f (radius n)
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    omega
  unfold initialWidth
  omega

theorem at_most_linear (n : Nat) : radius n ≤ 4*(n+2) := by
  have q := (square n).2
  rw [Nat.pow_two] at q
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (radius_pos n)) q

theorem thin_log {n W : Nat} (small : W ≤ 13*radius n) :
    W.log2 ≤ 7*logScale n := by
  by_cases m : W = 0
  · simp [m]
  have cap : W < 2^((n+2).log2+1+6) := by
    rw [Nat.pow_add]
    have a := at_most_linear n
    have b := Nat.lt_log2_self (n := n+2)
    omega
  have t := (Nat.log2_lt m).mpr cap
  unfold logScale; omega

end Reach.Thirds
