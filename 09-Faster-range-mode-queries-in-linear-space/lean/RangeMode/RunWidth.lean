module

public import RangeMode.RunProducts
public import RangeMode.Magnitude

@[expose] public section

namespace RangeMode.Run.Roots
open Probe

def mag (b : Nat) :=
  total (r b+1) (fun t => total (r b) (fun s => (factor (r b) t s).natAbs))

def baseSize (b : Nat) :=
  1 + 2^((r b+1)*b) + r b * mag b + (prod (r b) (r b)).natAbs

theorem one_le {n i : Nat} (hi : i < n) (f : Nat → Nat) : f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : i = n
    · subst i; omega
    · have := ih (by omega); omega

theorem factor_bound {b t s : Nat} (ht : t < r b+1) (hs : s < r b) :
    (factor (r b) t s).natAbs ≤ mag b :=
  Nat.le_trans (one_le hs (fun j => (factor (r b) t j).natAbs)) (one_le ht
    (fun i => total (r b) (fun j => (factor (r b) i j).natAbs)))

theorem scale_bound (b d : Nat) : (scale b d).natAbs ≤ baseSize b ^ d := by
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    rw [scale,Int.natAbs_mul,Nat.pow_succ']
    exact Nat.mul_le_mul (Nat.le_add_left _ _) ih

theorem sep {b d t : Nat} (ht : t < rank b (d+1)) :
    t / rank b d < r b+1 ∧ t%rank b d < rank b d := by
  have hp : 0 < rank b d := Nat.pow_pos (Nat.succ_pos _)
  exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rw [← show rank b (d+1) = (r b + 1) * rank b d from Nat.pow_succ']; exact ht),
    Nat.mod_lt _ hp⟩

theorem eval_bound {b d t : Nat} (hb : 0 < b) (ht : t < rank b d)
    (x : Nat) : (evalAt b d t x).natAbs ≤ baseSize b ^ d := by
  induction d generalizing t x with
  | zero => simp [evalAt]
  | succ d ih =>
    obtain ⟨hl,hr⟩ := sep ht
    rw [evalAt,Int.natAbs_mul,Nat.pow_succ']
    apply Nat.mul_le_mul _ (ih hr _)
    have he : point ((t/rank b d)*(x%b)) = (↑(2^((t/rank b d)*(x%b)) : Nat) : Int) := by
      rw [Int.natCast_pow]; rfl
    rw [he,Int.natAbs_natCast]
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt (Nat.mod_lt x hb)))
    unfold baseSize; omega

theorem out_bound {b d t F : Nat} {f : VectorI} (ht : t < rank b d)
    (hf : ∀ j, (f j).natAbs ≤ F) :
    (output b d t f).natAbs ≤ baseSize b ^ d * F := by
  induction d generalizing t f with
  | zero => simpa [output] using hf 0
  | succ d ih =>
    obtain ⟨hl,hr⟩ := sep ht
    rw [output,transform,Nat.pow_succ']
    apply Nat.le_trans (sum_bound (F := mag b * (baseSize b ^ d * F)) ?_)
    · rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    · intro s hs
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (factor_bound hl hs) (ih (f := fun j => f (s+b*j)) hr (fun _ => hf _))

theorem bit_bound {b d c : Nat} (hc : baseSize b ≤ 2^c) {x : Int}
    (hx : x.natAbs ≤ baseSize b ^ d) : x.natAbs ≤ 2^(c*d) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans hx (Nat.pow_le_pow_left hc _)

end RangeMode.Run.Roots
