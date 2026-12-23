module

public import Convolution.Peak.Main
public import Convolution.Witness.Program

@[expose] public section
set_option autoImplicit false

namespace MSSC

open Witness in
/-- A single serial schedule returning both values and least minimizers. -/
def peakWitness : Schedule := .seq
  (.seq (.localRun Start.prepare.program) (.pair (.localRun (.atom .fst)) peakAlgorithm))
  (.localRun Finish.recover.program)

open Witness in
theorem peak_witness_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) peakWitness (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(rate n+1) ∧
      32*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(peakRate n+1) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel peakWitness (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) peakWitness (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Start.runs
  obtain ⟨c,hc⟩ := Peak.raw
  obtain ⟨d,hd⟩ := Finish.runs
  obtain ⟨j,hj⟩ := chargeFor peakRate cube_peak a c d
  obtain ⟨e,he⟩ := Peak.translate j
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
  obtain ⟨h₁,h₂⟩ := he n b _ _ (hj n b t ht)
  exact ⟨_,_,_,hval,hidx,h,h₁,h₂,fun _ hl => h.evaluates hl,fun _ _ g => g.unique h⟩

end MSSC
