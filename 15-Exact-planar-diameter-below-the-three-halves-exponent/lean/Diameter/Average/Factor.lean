module

public import Diameter.Average.Euclid

@[expose] public section

/-!
# A common divisor with a total-length guarantee
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter



open Analysis

variable {Y : Type} {h k M s : Nat} {q c : Y → Nat}

def period (I : Index Y h) (q : Y → Nat) (k : Nat) : Meter Nat :=
  let t := combine q k I.list
  ⟨max 1 t.out,t.work+h+3⟩

def shrinkBy (q : Y → Nat) (s : Nat) (y : Y) := q y / s

theorem period_spec (I : Index Y h) (small : ∀ y, q y ≤ M) (cap : M < 2^k) :
    let t := period I q k
    0 < t.out ∧ t.out ≤ M+1 ∧ (∀ y, t.out ∣ q y) ∧
      (∀ d, (∀ y, d ∣ q y) → ∀ y, shrinkBy q t.out y ≤ q y / d) ∧
      t.work ≤ 1+(9*k+6)*h+h+3 := by
  let g := combine q k I.list
  obtain ⟨f,b⟩ := combine_spec q (fun y => Nat.lt_of_le_of_lt (small y) cap) I.list
  rw [I.length] at b
  have exact (d : Nat) : d ∣ g.out ↔ ∀ y, d ∣ q y := by
    simpa only [I.all,forall_const] using f d
  have a := (exact _).mp (Nat.dvd_refl _)
  change 0 < max 1 g.out ∧ max 1 g.out ≤ M+1 ∧
    (∀ y, max 1 g.out ∣ q y) ∧
    (∀ d, (∀ y, d ∣ q y) → ∀ y, shrinkBy q (max 1 g.out) y ≤ q y / d) ∧ _
  refine ⟨by omega,?_,?_,?_,Nat.add_le_add_right (Nat.add_le_add_right b _) _⟩
  · by_cases u : ∃ y, 0 < q y
    · obtain ⟨y,p⟩ := u
      have := Nat.le_trans (Nat.le_of_dvd p (a y)) (small y)
      omega
    have z : 0 ∣ g.out := (exact 0).mpr (fun y => by
      have : q y = 0 := Nat.eq_zero_of_not_pos (fun p => u ⟨y,p⟩)
      rw [this];exact Nat.dvd_refl _)
    have := Nat.eq_zero_of_zero_dvd z
    omega
  · intro y
    by_cases e : g.out = 0
    · simp [e]
    rw [Nat.max_eq_right (Nat.pos_of_ne_zero e)];exact a y
  intro d f y
  unfold shrinkBy
  by_cases p : 0 < q y
  · have l : 0 < g.out := Nat.pos_of_dvd_of_pos (a y) p
    exact Nat.div_le_div_left (Nat.le_trans (Nat.le_of_dvd l ((exact d).mpr f))
      (Nat.le_max_right ..)) (Nat.pos_of_dvd_of_pos (f y) p)
  simp [Nat.eq_zero_of_not_pos p]

theorem within {ys : List Y} (b : ∀ y, q y ≤ c y) (pos : 0 < s)
    (d : ∀ y, shrinkBy q k y ≤ q y / s)
    (bound : sumOf c ys ≤ M*s) : sumOf (shrinkBy q k) ys ≤ M := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [←sumOf_mul,Nat.mul_comm s M]
  exact Nat.le_trans (sumOf_le (fun y _ => Nat.le_trans (Nat.mul_le_mul_left _ (d y))
    (Nat.le_trans (Nat.mul_div_le ..) (b y)))) bound

end Diameter.Average
