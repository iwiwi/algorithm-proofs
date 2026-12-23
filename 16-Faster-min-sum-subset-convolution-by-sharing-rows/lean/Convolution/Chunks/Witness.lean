module

public import Convolution.Chunks.Program

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC
namespace Chunks

theorem scan_le (n b : Nat) : Wide.scanBudget n b+1 ≤ budget n b := by
  unfold Wide.scanBudget budget
  rw [Nat.mul_comm (2^n),Nat.mul_succ]
  exact Nat.add_le_add (Nat.mul_le_mul (linear_cost _) (cube_peak _)) (factor_pos _)

theorem arity_extra (n b : Nat) : arity (n+b) ≤ (n+2)^2 * arity b := by
  have h := Nat.le_trans (Nat.le_succ _) (Wide.io_width n b)
  have hc : 32 ≤ (n+2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 5
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [Nat.mul_pow,← Nat.pow_mul]
  apply Nat.le_trans (above _)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h (Nat.mul_le_mul_left _ (below b))) hc)
  rw [Nat.mul_right_comm,Nat.mul_comm (n+2) _,← Nat.pow_succ]
  exact Nat.le_refl _

theorem pack_le (n b : Nat) : budget n (n+b) ≤ (n+2)^3 * budget n b := by
  have h := Nat.le_trans (Nat.le_succ _) (Wide.io_width n b)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h (arity_extra n b)))
  exact Nat.le_of_eq (by unfold budget factor; rw [Nat.pow_succ _ 2]; ac_rfl)

theorem combined (a c d : Nat) :
    ∃ e, ∀ n b t : Nat, t ≤ (n+2)^c * budget n (n+b) →
    ((n+2)^a*(Wide.scanBudget n b+1) + (2+t+1) + 1 + (n+2)^d*(Wide.scanBudget n b+1) + 1)
      + 2*2^n*(n+b+2) ≤ (n+2)^e * budget n b := by
  have k := (Poly.base (fun i : Nat => i)).add (.const 2)
  have mid := ((Poly.const 2).add ((k.pow c).mul (k.pow 3))).add (.const 1)
  have hs := ((k.pow a).add mid).add (.const 1)
  obtain ⟨e,he⟩ := ((hs.add (k.pow d)).add (.const 1)).add ((Poly.const 2).mul k)
  refine ⟨e,?_⟩
  intro n b t ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (he n))
  simp only [Nat.add_mul,Nat.one_mul]
  have hp := bud_pos n b
  have ha := Nat.mul_le_mul_left ((n+2)^a) (scan_le n b)
  have hd := Nat.mul_le_mul_left ((n+2)^d) (scan_le n b)
  have hc := Nat.le_trans ht (Nat.mul_le_mul_left _ (pack_le n b))
  have hi := Nat.mul_le_mul_left 2 (io n b)
  rw [Nat.mul_assoc 2 (2^n),Nat.mul_assoc 2 (n+2),Nat.mul_assoc ((n+2)^c)]
  omega

end Chunks

/-- Least-witness schedule with the blockwise refinement algorithm. -/
def blockWitness : Schedule := .seq
  (.seq (.localRun Wide.prepare.program) (.pair (.localRun (.atom .fst)) blockAlgorithm))
  (.localRun Wide.recover.program)

open Witness in
theorem block_witness_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) blockWitness (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤ (n+2)^e*(Chunks.factor b*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤ (n+2)^e*(Chunks.factor b*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel blockWitness (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) blockWitness (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Wide.starts
  obtain ⟨c,hc⟩ := block_raw
  obtain ⟨d,hd⟩ := Wide.finishes
  obtain ⟨j,hj⟩ := Chunks.combined a c d
  obtain ⟨e,he⟩ := Chunks.translate j
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  have hf' := left_fits (show BlockFits n b f from ⟨hf,fu⟩)
  have hg' := right_fits (show BlockFits n b g from ⟨hg,gu⟩)
  obtain ⟨z,t,hz,hm,ht⟩ := hc n (n+b) _ _ hf'.1 hg'.1 hf'.2 hg'.2
  obtain ⟨hval,hidx⟩ := decode hf hg hz
  have hr := ha n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  have hs := hd n b z (hz.fits hf' hg')
  have hn : Time (.atom .fst) (arrays n (n+b) (left n f) (right n g)) (.num n) 2 :=
    .atom .fst (Nat.le_refl _)
  have hq := Allowance.pair (.localRun hn hn.space) hm (Nat.le_refl _)
  have h := Allowance.seq (.seq (.localRun hr hr.space) hq (Nat.le_refl _))
    (.localRun hs hs.space) (Nat.le_refl _)
  obtain ⟨h₁,h₂⟩ := he n b _ _ (hj n b t (Nat.le_trans (Nat.le_add_right _ _) ht))
  exact ⟨_,_,_,hval,hidx,h,h₁,h₂,fun _ hl => h.evaluates hl,fun _ _ g => g.unique h⟩

end MSSC
