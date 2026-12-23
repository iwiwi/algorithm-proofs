module

public import Convolution.Wide.Convert
public import Convolution.Witness.Decode

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

namespace MSSC
namespace Wide
open Witness

theorem starts :
    ∃ e, ∀ (n b : Nat) (f g : List Int), BlockFits n b f → BlockFits n b g →
    Time prepare.program (arrays n b f g) (arrays n (n+b) (left n f) (right n g))
      ((n+2)^e * (scanBudget n b+1)) := by
  obtain ⟨e,he⟩ := prepare.realized
  refine ⟨e,?_⟩
  intro n b f g hf hg
  let x : Start := ⟨n,b,f,g,hf,hg⟩
  have h : fits x.raw (arrays n b f g) := fits_pair (fits_nat.mpr rfl)
    (fits_pair (fits_nat.mpr rfl) (fits_pair ⟨_,rfl,Linked.map_int _⟩ ⟨_,rfl,Linked.map_int _⟩))
  obtain ⟨w,hw,hr⟩ := he x _ h
  obtain ⟨_,_,rfl,hn,_,_,rfl,hb,_,_,rfl,hl,hu⟩ := hw
  rw [fits_nat.mp hn,fits_nat.mp hb,ints_exact hl,ints_exact hu] at hr
  exact hr

theorem finishes :
    ∃ e, ∀ (n b : Nat) (z : List Int), BlockFits n (n+b+1) z →
    Time recover.program (.pair (.num n) (array z)) (.pair (array (high n z)) (array (low n z)))
      ((n+2)^e * (scanBudget n b+1)) := by
  obtain ⟨e,he⟩ := recover.realized
  refine ⟨e,?_⟩
  intro n b z hz
  let x : Finish := ⟨n,b,z,hz⟩
  have h : fits x.raw (.pair (.num n) (array z)) :=
    fits_pair (fits_nat.mpr rfl) ⟨_,rfl,Linked.map_int _⟩
  obtain ⟨w,⟨_,_,rfl,ha,hb⟩,hr⟩ := he x _ h
  rw [ints_exact ha,ints_exact hb] at hr
  exact hr

theorem scan_le (n b : Nat) : scanBudget n b+1 ≤ budget n b := by
  unfold scanBudget budget
  rw [Nat.mul_comm (2^n),Nat.mul_succ]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) (cube_peak _)) (Nat.pow_pos (Nat.succ_pos _))

theorem pack_le (n b : Nat) : budget n (n+b) ≤ (n+2)^2 * budget n b := by
  have h := Nat.le_trans (Nat.le_succ _) (io_width n b)
  unfold budget
  rw [← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

theorem charge (a c d : Nat) :
    ∃ e, ∀ n b t : Nat, t ≤ (n+2)^c * budget n (n+b) →
    ((n+2)^a*(scanBudget n b+1) + (2+t+1) + 1 + (n+2)^d*(scanBudget n b+1) + 1)
      + 2*2^n*(n+b+2)^2 ≤ (n+2)^e * budget n b := by
  have k := (Poly.base (fun i : Nat => i)).add (.const 2)
  have mid := ((Poly.const 2).add ((k.pow c).mul (k.pow 2))).add (.const 1)
  have hs := ((k.pow a).add mid).add (.const 1)
  obtain ⟨e,he⟩ := ((hs.add (k.pow d)).add (.const 1)).add ((Poly.const 2).mul (k.pow 2))
  refine ⟨e,?_⟩
  intro n b t ht
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (he n))
  simp only [Nat.add_mul,Nat.one_mul]
  have hp := bud_pos n b
  have ha := Nat.mul_le_mul_left ((n+2)^a) (scan_le n b)
  have hd := Nat.mul_le_mul_left ((n+2)^d) (scan_le n b)
  have hc := Nat.le_trans ht (Nat.mul_le_mul_left _ (pack_le n b))
  have hi := Nat.mul_le_mul_left 2 (io n b)
  rw [Nat.mul_assoc 2 (2^n),Nat.mul_assoc 2 ((n+2)^2),Nat.mul_assoc ((n+2)^c)]
  omega

end Wide

/-- Quadratic in precision for both work and peak, including the conversions. -/
def quadraticWitness : Schedule := .seq
  (.seq (.localRun Wide.prepare.program) (.pair (.localRun (.atom .fst)) quadraticAlgorithm))
  (.localRun Wide.recover.program)

open Witness in
theorem quadratic_witness_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (pace n) quadraticWitness (arrays n b f g) (.pair (array h) (array w)) a ∧
      (pace n+1)*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(rate n+1)) ∧
      32*a + 2*2^n*(n+b+2)^2 ≤ (n+2)^e*((b+1)^2*(peakRate n+1)) ∧
      (∀ fuel ≥ (pace n+1)*a, dispatch fuel quadraticWitness (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (pace n) quadraticWitness (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨a,ha⟩ := Wide.starts
  obtain ⟨c,hc⟩ := quadratic_raw
  obtain ⟨d,hd⟩ := Wide.finishes
  obtain ⟨j,hj⟩ := Wide.charge a c d
  obtain ⟨e,he⟩ := Wide.translate j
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
