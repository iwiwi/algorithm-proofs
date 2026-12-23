module

public import Convolution.Peak.Solve

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- The chart schedule with serial reuse, before witness packing. -/
def peakAlgorithm := Input.peakArrays.schedule

namespace Peak

theorem raw :
    ∃ d : Nat, ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (a : Nat),
      Convolution n f g h ∧ Allowance (pace n) peakAlgorithm (arrays n b f g) (array h) a ∧
      a ≤ (n+b+2)^d * (peakRate n+1) := by
  obtain ⟨d,hd⟩ := Input.peakArrays.realized
  refine ⟨d,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf hg fu gu
  obtain ⟨v,hv,hp⟩ := hd x x.memory x.stored
  rw [ints_exact hv] at hp
  exact ⟨_,_,x.correct.lists,hp,Nat.le_refl _⟩

theorem translate (d : Nat) :
    ∃ e : Nat, ∀ n b a io, a+io ≤ (n+b+2)^d*(peakRate n+1) →
      (pace n+1)*a+io ≤ (n+b+2)^e*(rate n+1) ∧
      32*a+io ≤ (n+b+2)^e*(peakRate n+1) := by
  refine ⟨d+5,?_⟩
  intro n b a io ha
  have hc : 32 ≤ (n+b+2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ n+b+2) 5
  rw [Nat.pow_add]
  constructor
  · apply Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left io (Nat.succ_pos _)) _)
    rw [← Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    rw [Nat.mul_left_comm, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (pace_upper n)
      (Nat.mul_le_mul (by omega) (Nat.le_succ _)))
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (by omega : 32*a+io ≤ 32*((n+b+2)^d*(peakRate n+1)))
      (Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_of_eq (Nat.mul_comm ..)))

end Peak

theorem peak_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (a : Nat),
      Convolution n f g h ∧ Allowance (pace n) peakAlgorithm (arrays n b f g) (array h) a ∧
      (pace n+1)*a + 2^n*(n+b+2)^3 ≤ (n+b+2)^e*(rate n+1) ∧
      32*a + 2^n*(n+b+2)^3 ≤ (n+b+2)^e*(peakRate n+1) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel peakAlgorithm (arrays n b f g) = some (array h)) ∧
      ∀ y a', Allowance (pace n) peakAlgorithm (arrays n b f g) y a' → y = array h := by
  obtain ⟨d,hd⟩ := Peak.raw
  have h := (Poly.base (fun i : Nat => i)).add (.const 2)
  obtain ⟨j,hj⟩ := (h.pow d).add (h.pow 3)
  obtain ⟨e,he⟩ := Peak.translate j
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨r,a,hr,hp,ha⟩ := hd n b f g hf hg fu gu
  have io : 2^n*(n+b+2)^3 ≤ (n+b+2)^3*(peakRate n+1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (cube_peak _) (Nat.le_succ _))
  have hw := Nat.mul_le_mul_right (peakRate n+1) (hj (n+b))
  rw [Nat.add_mul] at hw
  obtain ⟨h₁,h₂⟩ := he n b a _ (Nat.le_trans (Nat.add_le_add ha io) hw)
  exact ⟨r,a,hr,hp,h₁,h₂,fun _ h => hp.evaluates h,fun _ _ h => h.unique hp⟩

end MSSC
