module

public import Convolution.Witness.Convert
public import Convolution.Witness.Decode
public import Convolution.Main

@[expose] public section
set_option autoImplicit false

namespace MSSC
namespace Witness

/-- Combine the two linear scans, the call with n extra bits,
the sequencing cost and a separate allowance for input and output. -/
theorem chargeFor (r : Nat → Nat) (lower : ∀ n, 2^n ≤ r n) (a c d : Nat) :
    ∃ e, ∀ n b t : Nat, t ≤ (n+(n+b)+2)^c * (r n+1) →
    ((n+b+2)^a*(2^n+1) + (2+t+1) + 1 + (n+b+2)^d*(2^n+1) + 1)
      + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (r n+1) := by
  have h := Poly.base (fun i : Nat => i)
  have k := h.add (.const 2)
  have mid := ((Poly.const 2).add (((h.add h).add (.const 2)).pow c)).add (.const 1)
  have hs := ((k.pow a).add mid).add (.const 1)
  obtain ⟨e,he⟩ := ((hs.add (k.pow d)).add (.const 1)).add ((Poly.const 2).mul (k.pow 3))
  refine ⟨e,?_⟩
  intro n b t ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (he (n+b)))
  simp only [Nat.add_mul,Nat.one_mul]
  have hr := lower n
  have ha := Nat.mul_le_mul_left ((n+b+2)^a) (Nat.add_le_add_right hr 1)
  have hd := Nat.mul_le_mul_left ((n+b+2)^d) (Nat.add_le_add_right hr 1)
  have hc := Nat.le_trans ht (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (show n+(n+b)+2 ≤ n+b+(n+b)+2 by omega) c))
  have hi := Nat.mul_le_mul_left (2*(n+b+2)^3) (Nat.le_trans hr (Nat.le_add_right _ 1))
  rw [Nat.mul_right_comm 2 (2^n)]
  omega

theorem charge (a c d : Nat) :
    ∃ e, ∀ n b t : Nat, t ≤ (n+(n+b)+2)^c * (rate n+1) →
    ((n+b+2)^a*(2^n+1) + (2+t+1) + 1 + (n+b+2)^d*(2^n+1) + 1)
      + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (rate n+1) :=
  chargeFor rate cube_le_rate a c d

end Witness

open Witness in
/-- Pack, compute the signed convolution once, and extract the two results. -/
def witnessAlgorithm : Program := .seq
  (.seq Start.prepare.program (.pair (.atom .fst) algorithm)) Finish.recover.program

open Witness in
theorem witness_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (t : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Time witnessAlgorithm (arrays n b f g) (.pair (array h) (array w)) t ∧
      Space witnessAlgorithm (arrays n b f g) (.pair (array h) (array w)) (32*t) ∧
      t + 2*2^n*(n+b+2)^3 ≤ (n+b+2)^e * (rate n + 1) ∧
      (∀ fuel ≥ t, execute fuel witnessAlgorithm (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y t', Time witnessAlgorithm (arrays n b f g) y t' → y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Start.runs
  obtain ⟨c,hc⟩ := algorithm_correct
  obtain ⟨d,hd⟩ := Finish.runs
  obtain ⟨e,he⟩ := charge a c d
  refine ⟨e,?_⟩
  intro n b f g hf hg fu gu
  have hf' := left_fits (show BlockFits n b f from ⟨hf,fu⟩)
  have hg' := right_fits (show BlockFits n b g from ⟨hg,gu⟩)
  obtain ⟨z,t,hz,hm,_,ht,_⟩ := hc n (n+b) _ _ hf'.1 hg'.1 hf'.2 hg'.2
  obtain ⟨hval,hidx⟩ := decode hf hg hz
  have hr := ha n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  have hs := hd n b z (hz.fits hf' hg')
  have hn : Time (.atom .fst) (arrays n (n+b) (left n f) (right n g)) (.num n) 2 :=
    .atom .fst (Nat.le_refl _)
  have hq := Run.pair hn hm (Nat.le_refl _)
  have hp := Run.seq (Run.seq hr hq (Nat.le_refl _)) hs (Nat.le_refl _)
  exact ⟨_,_,_,hval,hidx,hp,hp.space,he n b t (Nat.le_trans (Nat.le_add_right _ _) ht),
    fun _ hl => hp.computes hl,fun _ _ h => h.unique hp⟩

end MSSC
