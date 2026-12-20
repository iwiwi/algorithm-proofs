module

public import Lift.Covering

/-! # Random preferences and incompatible reversals -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

variable {n m : Nat} {α β : Type}

def Agrees (mask bits p : Word n) : Prop := ∀ i, mask i = true → bits i=p i

theorem agrees_snoc (mask bits : Word (n+1)) (p : Word n) (b : Bool) :
    Agrees mask bits (snocWord p b) ↔ Agrees (initWord mask) (initWord bits) p ∧
    (mask (Fin.last n)=true → bits (Fin.last n)=b) := by
  constructor
  · intro h
    constructor
    · intro i hi
      have he := h ⟨i.val, by omega⟩ hi
      simp only [snocWord,i.isLt,↓reduceDIte] at he
      exact he
    · intro hi
      simpa [snocWord] using h (Fin.last n) hi
  · rintro ⟨h,hb⟩ i hi
    by_cases hlt : i.val < n
    · rw [snocWord,dite_eq_left hlt]
      exact h ⟨_,hlt⟩ hi
    · have he : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      simpa [snocWord] using hb hi

theorem weight_last (x : Word (n+1)) :
    weight x = weight (initWord x) + (if x (Fin.last n) then 1 else 0) := by
  have he : x=snocWord (initWord x) (x (Fin.last n)) := by
    funext i
    rw [snocWord]
    split
    · rfl
    · have he : i = Fin.last n := Fin.ext (by simp; omega)
      rw [he]
  exact (congrArg weight he).trans (weight_snoc _ _)

/-- Number of preferences agreeing on every reversible position. -/
theorem agreeing (mask bits : Word n) :
    sumListRat (fun p => ind (Agrees mask bits p)) (allWords n) * expense (weight mask) =
    expense n := by
  induction n with
  | zero =>
    have ha : Agrees mask bits Fin.elim0 := fun i => Fin.elim0 i
    rw [allWords,sumListRat,sumListRat,ind_of ha,Rat.add_zero,Rat.one_mul]
    have he := weight_le 0 mask; rw [show weight mask = 0 by omega]
  | succ n ih =>
    have h := ih (initWord mask) (initWord bits)
    rw [allWords,sumListRat_append,sumListRat_map,sumListRat_map,weight_last,expense_add,
      expense_add]
    simp only [agrees_snoc,ind_and,num_sum_right]
    have he₀ : expense 0=1 := rfl
    have he₁ : expense 1=2 := rfl
    cases hm : mask (Fin.last n) <;> cases hb : bits (Fin.last n) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, false_implies, implies_true, true_implies,
        ↓reduceIte,ind_of trivial,ind_not (P:=False) id,he₀,he₁] <;> grind

theorem all_length (n : Nat) : (allWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allWords,ih,Nat.pow_succ,Nat.mul_two]

def discount (mask : Word n) := (expense (weight mask))⁻¹

theorem discount_nn (mask : Word n) : 0 ≤ discount mask :=
  Rat.le_of_lt (Rat.inv_pos.mpr (expense_pos _))

theorem pref_count (mask bits : Word n) :
    sumListRat (fun p => ind (Agrees mask bits p)) (allWords n) =
      expense n * discount mask := by
  rw [discount,← agreeing mask bits,Rat.mul_assoc,Rat.mul_inv_cancel _
    (by have := expense_pos (weight mask); grind),Rat.mul_one]

/-- Average a cover over the preferred orientations, charging only
for the reversible positions at each realization. -/
theorem average {l : List α} {out : α → β} {f : α → Rat} (mask bits : α → Word n)
    (hc : ∀ p, Covers l out (fun y => ind (Agrees (mask y) (bits y) p) * f y)) :
    Covers l out (fun y => discount (mask y) * f y) := by
  intro x
  apply Rat.le_of_mul_le_mul_left _ (expense_pos n)
  have hs := sumListRat_mono (l:=allWords n) (fun p _ => hc p x)
  rw [sumListRat_const,all_length,sumListRat_swap] at hs
  refine Rat.le_trans hs ?_
  rw [← sumListRat_smul]
  apply sumListRat_mono
  intro y _
  rw [sumListRat_smul,num_sum_right,pref_count]; grind

theorem max_exists {P : α → Prop} (f : α → Nat) (b : Nat) (hx : ∃ x, P x)
    (hb : ∀ x, f x ≤ b) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  suffices ∀ k, (∀ x, P x → f x ≤ k) → ∃ x, P x ∧ ∀ y, P y → f y ≤ f x from
    this b (fun x _ => hb x)
  intro k hk
  induction k with
  | zero =>
    obtain ⟨x,hx⟩ := hx
    exact ⟨x,hx,fun y hy => Nat.le_trans (hk y hy) (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases h : ∃ x, P x ∧ f x = k+1
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x,hx,fun y hy => he.symm ▸ hk y hy⟩
    · apply ih
      intro x hp
      have := hk x hp
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne this (fun he => h ⟨_,hp,he⟩))

end Profiles
end VariableTree
