module
public import Planar.HIO

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Target
variable {n m k D E W : Nat}

namespace Device
variable (v : Device)

theorem polynomial : ∃ b, ∀ n, v.words n + v.cap n ≤ (n+2)^b := by
  let G : Ctx Nat := ⟨id, fun _ => nil⟩
  let H := G.prepare
  have u : H.Small id := G.preparing
  have p : H.Small v.cap :=
    (Ctx.Small.const H 64).mul (((u.add (Ctx.Small.const H 2)).pow v.exponent).add
      (Ctx.Small.const H 1))
  have t := p.add (Ctx.Small.const H 1)
  have a : H.Small (fun n => arrays (v.cap n)) :=
    (((Ctx.Small.const H 7).mul (t.pow 2)).add ((Ctx.Small.const H (3+1+2+5)).mul t)).add
      ((Ctx.Small.const H 64).mul t)
  exact Ctx.polynomial_iff.mpr
    ((((a.add (Ctx.Small.const H (codeWords v.p))).add (Ctx.Small.const H v.exponent)).add
      (Ctx.Small.const H 1)).add p)
end Device

def allowance (n h k : Nat) := lg h n * nominal n^k

theorem poly_allowance {h n k b : Nat} (two : 2 ≤ n) (d : h+k ≤ b) :
    allowance n h k ≤ (n+2)^b := by
  have p : nominal n ≤ n := Nat.le_trans (Nat.le_self_pow (by decide : 23 ≠ 0) _)
    (nominal_down (by omega))
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) d)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log2_le_self _) _) _)
    (Nat.pow_le_pow_left (by omega) _)

theorem add_allowance (n h k e : Nat) :
    21*allowance n h k + lg e n ≤ allowance n (h+e+5) k := by
  have a : allowance n h k ≤ allowance n (h+e) k :=
    Nat.mul_le_mul_right _ (lg_mono (by omega) _)
  have b : lg e n ≤ allowance n (h+e) k :=
    Nat.le_trans (lg_mono (Nat.le_add_left e h) _)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (nominal_pos _)))
  have r : 32 ≤ lg 5 n := Nat.pow_le_pow_left (by omega : 2 ≤ n.log2+2) 5
  have t : allowance n (h+e+5) k = lg 5 n * allowance n (h+e) k := by
    unfold allowance;rw [←lg_add];ac_rfl
  have := Nat.mul_le_mul_right (allowance n (h+e) k) r
  rw [t];omega

end Planar.SCPU.Heap
