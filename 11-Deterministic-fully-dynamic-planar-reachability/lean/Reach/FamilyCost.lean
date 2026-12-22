module
public import Reach.MarkCount

@[expose] public section

/-! Explicit worst-case table traffic in a batch. Here k includes
all marked ports. Every component given a new representation must
contain a marked port, or can be counted separately. -/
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

def perPort := 2*(522757*(31*2400001))*4^5*6

omit [DecidableEq V] in
theorem paid_total (size : U.length ≤ 6*n) (ed : i ≤ 6*k) (added : j ≤ k)
    (t : time ≤ 2*((3*(i*(2*toll U.length))+k)*rateStep n)+j) :
    bound n 1 2 (k*perPort) 5 time := by
  have u := cost size
  have a : 1 ≤ scale (6*n) 2 := Nat.pow_pos (by unfold logScale; omega)
  have b : (3*(i*(2*toll U.length))+k) ≤ (k*261378)*scale (6*n) 2 := by
    have z := Nat.mul_le_mul_right (2*toll U.length) ed
    have w := Nat.mul_le_mul_left k (show 18*(2*toll U.length)+1 ≤
        261378*scale (6*n) 2 by omega)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc k 261378,Nat.mul_left_comm k 18] at w
    rw [Nat.mul_assoc] at z
    omega
  have h := Nat.mul_le_mul_left k a
  rw [Nat.mul_one] at h
  have g : 2*(3*(i*(2*toll U.length))+k)+j ≤ (k*522757)*scale (6*n) 2 := by
    rw [Nat.mul_comm k, Nat.mul_assoc 261378] at b
    rw [Nat.mul_comm k 522757, Nat.mul_assoc 522757]
    omega
  have z := units_mul (Nat.le_refl (31*scale (6*n) 1)) (Nat.le_refl (2400001*units (6*n) 2))
  change rateStep n ≤ (31*2400001)*units (6*n) 3 at z
  have q := units_mul g z
  have u' : time ≤ ((k*522757)*(31*2400001))*units (6*n) 5 := by
    apply Nat.le_trans _ q
    have := Nat.le_mul_of_pos_right j (rate_pos n)
    rw [Nat.add_mul,Nat.mul_assoc 2]
    omega
  have e := rescale (Nat.le_refl (6*n)) (by decide) (unit_bound u')
  unfold perPort
  exact (show 2*(k*522757*(31*2400001))*4^5*6 =
    k*(2*(522757*(31*2400001))*4^5*6) by ac_rfl) ▸ e

end Reach.Pairs
