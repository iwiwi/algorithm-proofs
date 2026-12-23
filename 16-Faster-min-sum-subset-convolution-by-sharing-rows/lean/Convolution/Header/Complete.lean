module

public import Convolution.Header.Prepare

@[expose] public section
set_option autoImplicit false

namespace MSSC.Header

/-- The complete value program. Its only input is the pair of arrays. -/
def values := Program.seq prepare algorithm

theorem verified :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (t : Nat),
      Convolution n f g h ∧ Time values (.pair (array f) (array g)) (array h) t ∧
      Space values (.pair (array f) (array g)) (array h) (32*t) ∧
      t + 2^n * (n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel values (.pair (array f) (array g)) = some (array h)) ∧
      ∀ y t', Time values (.pair (array f) (array g)) y t' → y = array h := by
  obtain ⟨d,hd⟩ := algorithm_correct
  obtain ⟨e,he⟩ := charge rate cube_le_rate d
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨k,hk,hf',hg',hr⟩ := runs hf hg fu gu
  obtain ⟨h,t,hc,ht,_,hb,_⟩ := hd n k f g hf hg hf' hg'
  have hw := Run.seq hr ht (Nat.le_refl _)
  have hi := he n b k t hk (Nat.le_trans (Nat.le_add_right _ _) hb)
  refine ⟨h,_,hc,hw,hw.space,?_,fun _ hn => hw.computes hn,fun _ _ hu => hu.unique hw⟩
  rw [Nat.mul_assoc 2] at hi
  simp only [Meter.link]
  omega

/-- The complete program for the minima and their least witnesses. -/
def both := Program.seq prepare witnessAlgorithm

theorem witnesses :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time both (.pair (array f) (array g)) (.pair (array h) (array w)) t ∧
      Space both (.pair (array f) (array g)) (.pair (array h) (array w)) (32*t) ∧
      t + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel both (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y t', Time both (.pair (array f) (array g)) y t' → y = .pair (array h) (array w) := by
  obtain ⟨d,hd⟩ := witness_correct
  obtain ⟨e,he⟩ := charge rate cube_le_rate d
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨k,hk,hf',hg',hr⟩ := runs hf hg fu gu
  obtain ⟨h,w,t,hc,hv,ht,_,hb,_⟩ := hd n k f g hf hg hf' hg'
  have hw := Run.seq hr ht (Nat.le_refl _)
  have hi := he n b k t hk (Nat.le_trans (Nat.le_add_right _ _) hb)
  exact ⟨h,w,_,hc,hv,hw,hw.space,hi,fun _ hn => hw.computes hn,fun _ _ hu => hu.unique hw⟩

/-- The schedule with serial reuse, including the initial two scans. -/
def serial := Schedule.seq (.localRun prepare) peakWitness

theorem streamed :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) serial (.pair (array f) (array g)) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(rate n+1) ∧
      32*a + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e*(peakRate n+1) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel serial (.pair (array f) (array g)) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) serial (.pair (array f) (array g)) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨d,hd⟩ := peak_witness_correct
  obtain ⟨j,hj⟩ := charge peakRate cube_peak d
  obtain ⟨e,he⟩ := Peak.translate j
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨k,hk,hf',hg',hr⟩ := runs hf hg fu gu
  obtain ⟨h,w,a,hc,hv,ht,_,hb,_⟩ := hd n k f g hf hg hf' hg'
  have hw := Allowance.seq (.localRun hr hr.space) ht (Nat.le_refl _)
  obtain ⟨h₁,h₂⟩ := he n b _ _ (hj n b k a hk (by omega))
  exact ⟨h,w,_,hc,hv,hw,h₁,h₂,fun _ hn => hw.evaluates hn,fun _ _ hu => hu.unique hw⟩

end MSSC.Header
