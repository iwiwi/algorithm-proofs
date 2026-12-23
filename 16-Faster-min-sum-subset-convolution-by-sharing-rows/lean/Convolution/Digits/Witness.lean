module

public import Convolution.Digits.Budget

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Flat signed arrays, including least witnesses, the cost of
preparing and recovering them and agreement with the interpreter. -/

namespace MSSC

def digitAlgorithm (j : Nat) : Schedule := (Heavy.program j).schedule

theorem digit_raw (j : Nat) :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h : List Int) (a : Nat),
      Convolution n f g h ∧
      Allowance (pace n) (digitAlgorithm j) (arrays n b f g) (array h) a ∧
      a ≤ (n+bits (b+1)+2)^e * (Heavy.weight j n b * peakRate n+1) := by
  obtain ⟨e,he⟩ := (Heavy.program j).realized
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨x,rfl,rfl,rfl,rfl⟩ := Input.list_model n b f g hf hg fu gu
  obtain ⟨v,hv,hr⟩ := he x x.memory x.stored
  rw [show v = flat x.n x.solve from ints_exact hv] at hr
  exact ⟨_,_,x.correct.lists,hr,Nat.le_refl _⟩

def digitWitness (j : Nat) : Schedule := .seq
  (.seq (.localRun Wide.prepare.program) (.pair (.localRun (.atom .fst)) (digitAlgorithm j)))
  (.localRun Wide.recover.program)

open Witness in
theorem digit_witness_correct (j : Nat) :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) (digitWitness j) (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2) ≤
        (Heavy.meter n b+2)^e*(Heavy.weight j n (n+b)*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (Heavy.meter n b+2)^e*(Heavy.weight j n (n+b)*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel (digitWitness j) (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) (digitWitness j) (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Wide.starts
  obtain ⟨c,hc⟩ := digit_raw j
  obtain ⟨d,hd⟩ := Wide.finishes
  obtain ⟨l,hl⟩ := Heavy.combined j a c d
  obtain ⟨e,he⟩ := Heavy.translate j l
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
  obtain ⟨h₁,h₂⟩ := he n b _ _ (hl n b t ht)
  exact ⟨_,_,_,hval,hidx,h,h₁,h₂,fun _ hi => h.evaluates hi,fun _ _ g => g.unique h⟩

end MSSC
