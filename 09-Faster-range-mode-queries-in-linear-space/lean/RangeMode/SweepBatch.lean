module

public import RangeMode.SweepPattern

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

theorem trim {d D : Nat} {S : Mask} (h : d ≤ D) (hh : ∀ k, S k → k < d) :
    weight D S = weight d S := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [weight,Mix.total_plus]
  have he : total e (fun i => bit (S (d+i))) = 0 := by
    apply total_eq_zero
    intro i _
    apply Bool.eq_false_iff.mpr
    intro h; have := hh _ h; omega
  rw [he,Nat.add_zero]; rfl

namespace Zone

def short (z : Zone) (P : Prefixes) (l g h : Nat) :=
  decide (z.s*weight z.d ((z.row P l).step z.s g h) ≤ 8*z.d)

theorem list_size {z : Zone} {P : Prefixes} {l g h : Nat} (hh : z.short P l g h) :
    weight z.a.b.p.D (z.lookup P l h (z.code P l g h)) ≤ 9*z.s*z.B := by
  rw [trim (S := z.lookup P l h (z.code P l g h)) z.within (fun k h => (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1))]
  let u := z.row P l
  let F := fun i => z.diff P h (z.selectedRef P l g i)
  let T := fun i => z.level P g h (z.selectedRef P l g i)
  let U := fun i k => decide (bucket z.d z.B (F i) k = T i)
  have hb : weight z.d (u.step z.s g h) ≤ 8*z.s*z.B := by
    apply Nat.le_of_mul_le_mul_left _ z.hp
    apply Nat.le_trans (of_decide_eq_true hh)
    exact Nat.le_of_eq (by rw [d,Nat.pow_two]; ac_rfl)
  apply Nat.le_trans _ (Nat.le_trans (Nat.add_le_add hb (Nat.le_refl (z.s*z.B)))
    (by rw [Nat.mul_assoc 8,Nat.mul_assoc 9]; omega))
  apply union_le U _ (fun _ _ => bucket_weight z.bp _ _ _)
  intro k _ hx
  obtain ⟨hk,h₁⟩ := (z.lookup_iff ..).mp hx
  by_cases hu : ∃ i < z.s, U i k = true
  · exact Or.inr hu
  left
  apply (u.keep_iff ..).mpr
  intro i hi hl
  have he : u.P = z.cap := (z.same P l).2.2.1
  rw [he] at hl
  have hh' : bucket z.d z.B (F i) k < T i := Nat.lt_of_le_of_ne (h₁ i hi hl)
    (fun hx => hu ⟨i,hi,decide_eq_true hx⟩)
  have hv : u.v = z.v P := (z.same P l).2.2.2
  rw [hv]
  exact (z.iff_diff ..).mpr (rounded hk hh')

def phaseIndex (z : Zone) (P : Prefixes) (n g h : Nat) :=
  Directory.champion (fun l => bit (z.short P l g h)) n

theorem phase_spec {z : Zone} {P : Prefixes} {n g h : Nat}
    (he : z.ok P g h) (hf : (z.row P n).E g h = false) :
    z.phaseIndex P n g h < n ∧ z.short P (z.phaseIndex P n g h) g h := by
  obtain ⟨a,ha,_,ht⟩ := Pool.assigned (p := z.initial P) (s := z.s) (i := n) he hf
  have hh : z.short P a g h = true := decide_eq_true ht
  obtain ⟨hl,hu⟩ := Directory.champion_spec (Nat.zero_lt_of_lt ha)
    (fun l => bit (z.short P l g h))
  have hx : bit (z.short P a g h) ≤ bit (z.short P (z.phaseIndex P n g h) g h) := hu a ha
  refine ⟨hl,?_⟩
  cases h₁ : z.short P (z.phaseIndex P n g h) g h
  · simp [hh,h₁,bit] at hx
  · rfl

theorem leftover (z : Zone) (P : Prefixes) (n : Nat) :
    2^n*(z.cap*sumMask z.G z.G (z.row P n).E) ≤
      z.cap*z.G^2 + 2^n*(2*(z.s*((z.s+4)^2*z.G^2))) :=
  Pool.times (z.initial P) z.s n z.dp

end Zone

end RangeMode.Sweep
