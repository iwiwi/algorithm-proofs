module

public import Lift.Boundary

/-! # The local price inequality and its consequence for every width -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

open ReserveLiftRate

variable {j d m D R : Nat}

/-- Four counts, padded with zero mixed pairs below a leaf. -/
structure Stat where
  ones : Nat
  mixed : Nat
  low : Nat
  high : Nat

def Stat.join (u v : Stat) : Stat :=
  ⟨u.ones + v.ones, v.ones - u.ones, u.mixed, v.mixed⟩

def stat : {j : Nat} → DataAt j → Stat
  | 0, .leaf k => ⟨k,0,0,0⟩
  | _+1, .fork u v => (stat u).join (stat v)

theorem ones_eq (p : DataAt d) : (stat p).ones = load p := by
  induction p with
  | leaf => rfl
  | fork u v hu hv => simp only [stat,Stat.join,hu,hv,load]

/-- The number of bits charged to a split. -/
def fee (M : Nat) (s t : Stat) := ticket M (s.ones+t.ones) s.ones

theorem bill_join (m : Nat) (u v : DataAt d) :
    bill m (.fork u v) = fee (width d m) (stat u) (stat v) + bill m u + bill m v := by
  rw [fee, ones_eq,ones_eq,bill]

theorem cut_zero {j : Nat} (p : DataAt (0+j)) : stat (prefixData 0 j p) = stat p := by
  induction j with
  | zero => cases p; rfl
  | succ j ih =>
    cases p with | fork u v => rw [prefixData,stat,stat,ih,ih]

theorem mixed_eq (p : DataAt (d+(j+1))) :
    (stat (prefixData d (j+1) p)).mixed = (stat p).mixed := by
  cases p with
  | fork u v => simp only [prefixData,stat,Stat.join,ones_eq,prefix_load]

theorem cut_two (p : DataAt (d+2)) : stat (prefixData d 2 p) = stat p := by
  cases p with
  | fork u v =>
    rw [prefixData,stat,stat]
    simp only [Stat.join,ones_eq,prefix_load,mixed_eq]

/-- The height, the history, the four local counts and a total
number of bits determine an integer value. -/
abbrev Value := Nat → History → Stat → Nat → Nat

def LocalBounds (R D m : Nat) (A : Value) : Prop :=
  ∀ k ≤ D, ∀ h, ∀ s : Stat, s.ones ≤ width k m → s.mixed ≤ width k m →
    s.low ≤ width k m → s.high ≤ width k m → ∀ t ≤ ceiling m k,
      min s.ones (width k m - s.ones) * scale R ≤ 2^43 * A k h s t ∧
      A k h s t ≤ 9 * scale R * width k m

/-- Only panels of one, two or three levels occur in this test.
For each child, t or u pays for all its splits including those
above the frontier. No permutation choices below it occur. -/
def LocalStep (F : Bound) (D m : Nat) (A : Value) : Prop :=
  ∀ d j : Nat, (d = 0 ∨ j = 2) → j ≤ 2 → d+j+1 ≤ D →
    ∀ p ∈ panels (width d m) j, ∀ q ∈ panels (width d m) j,
    ∀ t ≤ ceiling m (d+j), ∀ u ≤ ceiling m (d+j),
    let s := stat p
    let v := stat q
    let z := fee (width (d+j) m) s v + t + u
    Test F D m d (.fork p q) z →
      ∀ h, Pays m h (d+j) (A (d+j+1) h (s.join v) z)
        (A (d+j) h.lower s t) (A (d+j) h.upper v u)

def LocalPrices (F : Bound) (R : Nat) : Prop :=
  ∃ A : Value, LocalBounds R (32*R) (2^(6*R)) A ∧ LocalStep F (32*R) (2^(6*R)) A

def applyPrice (m : Nat) (A : Value) : Prices :=
  fun {d} h p => A d h (stat p) (bill m p)

theorem stat_mem {p : DataAt d} (hp : p ∈ panels m d) :
    (stat p).ones ≤ width d m ∧ (stat p).mixed ≤ width d m ∧
    (stat p).low ≤ width d m ∧ (stat p).high ≤ width d m := by
  induction p with
  | leaf k =>
    simp [panels] at hp
    simp only [stat,width]; omega
  | @fork k a b ih₀ ih₁ =>
    simp [panels] at hp
    have := ih₀ hp.1
    have := ih₁ hp.2
    simp only [stat,width,Stat.join]
    omega

theorem local_step {F : Bound} (hf : Majorant F) {A : Value} (ha : LocalStep F D m A)
    (hj : d=0 ∨ j=2) (hn : j ≤ 2) (hd : d+j+1 ≤ D)
    {p q : DataAt (d+j)} (hp : p ∈ panels m (d+j)) (hq : q ∈ panels m (d+j))
    (hr : risk m (.fork p q) = exposure d m (j+1) (.fork p q))
    (hl : Large D m (.fork p q)) (h : History) :
    Pays m h (d+j) (applyPrice m A h (.fork p q))
      (applyPrice m A h.lower p) (applyPrice m A h.upper q) := by
  have eq : ∀ u : DataAt (d+j), stat (prefixData d j u) = stat u := by
    rcases hj with h|h
    · subst d; exact cut_zero
    · subst j; exact cut_two
  have hmem : Panel.fork p q ∈ panels m (d+(j+1)) := by
    change Panel.fork p q ∈ panels m (d+j+1)
    rw [panels]
    exact List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hq,rfl⟩⟩
  unfold Large at hl; rw [hr] at hl
  have ht := trunc_test (j:=j+1) (d:=d) hf (by omega) hmem hl
  have hw := ha d j hj hn hd _ (prefix_mem hp) _ (prefix_mem hq)
    _ (bill_le m p) _ (bill_le m q)
  simp only [prefixData,bill_join] at ht
  dsimp only at hw
  rw [eq,eq] at hw
  simp only [applyPrice,stat,bill_join]
  exact hw ht h

theorem criterion_of_local {F : Bound} (hf : Majorant F) (hx : LocalPrices F R) :
    Criterion R := by
  obtain ⟨A,hb,ha⟩ := hx
  refine ⟨@applyPrice (2^(6*R)) A,?_,?_⟩
  · intro d hd p hp h
    obtain ⟨hx,hy,hz,hw⟩ := stat_mem hp
    have := hb d hd h _ hx hy hz hw _ (bill_le _ p)
    rw [ones_eq] at this
    exact this
  · intro d hd p hp q hq hl h
    match d with
    | 0 => exact local_step (d:=0) (j:=0) hf ha (by decide) (by decide) hd hp hq rfl hl h
    | 1 => exact local_step (d:=0) (j:=1) hf ha (by decide) (by decide) hd hp hq rfl hl h
    | d+2 => exact local_step (d:=d) (j:=2) hf ha (.inr rfl) (by decide) hd hp hq rfl hl h

noncomputable def exactImages : Bound := fun d m {_} q => images d m q

/-- Main conditional statement with a purely local, finite hypothesis. -/
theorem upper_of_local (h : LocalPrices exactImages R0) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ net : List (Nat × Nat),
      IsSortingNet n net ∧
      ∀ m : Nat, n ≤ 2^m → 100*net.length ≤ 667*n*m + C*n :=
  upper_of_criterion (criterion_of_local (F:=exactImages) (by intro _ _ _ _ _ _; exact Rat.le_refl) h)

end Profiles
end VariableTree
