module

public import Lift.Dominate

/-! # Independent pair factors and marginalization of the marks -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n : Nat} {α : Type}

/-- A product over consecutive pairs, in their shuffled order. -/
def before (x : Fin (2*(n+1)) → α) (i : Fin (2*n)) := x ⟨i.val,by omega⟩
def penultimate (x : Fin (2*(n+1)) → α) := x ⟨2*n,by omega⟩
def lastSlot (x : Fin (2*(n+1)) → α) := x ⟨2*n+1,by omega⟩
def pairs (w : α → α → Rat) : {n : Nat} → (Fin (2*n) → α) → Rat
  | 0, _ => 1
  | n+1, x => pairs (n:=n) w (before x) * w (penultimate x) (lastSlot x)

def appendTwo (x : Row (2*n)) (a b : Color) : Row (2*(n+1)) := push (push x a) b
def appendBit (x : Word (2*n)) (a b : Bool) : Word (2*(n+1)) := snocWord (snocWord x a) b

theorem pairs_color (w : Penalty) (x : Row (2*n)) (a b : Color) :
    pairs w (appendTwo x a b) = pairs w x * w a b := by
  have he : before (appendTwo x a b) = x := by
    funext i
    simp [appendTwo,before,push,i.isLt,show i.val<2*n+1 by omega]
  rw [pairs,he]
  simp [appendTwo,penultimate,lastSlot,push]

theorem pairs_bits (w : Bool → Bool → Rat) (x : Word (2*n)) (a b : Bool) :
    pairs w (appendBit x a b) = pairs w x * w a b := by
  have he : before (appendBit x a b) = x := by
    funext i
    simp [appendBit,before,snocWord,i.isLt,show i.val<2*n+1 by omega]
  rw [pairs,he]
  simp [appendBit,penultimate,lastSlot,snocWord]

theorem pairs_nn {w : α → α → Rat} (hw : ∀ a b, 0 ≤ w a b) (x : Fin (2*n) → α) :
    0 ≤ pairs w x := by
  induction n with
  | zero => rw [pairs]; decide
  | succ n ih => rw [pairs]; exact rat_mul_nonneg (ih _) (hw _ _)

theorem rows_add (f : Row (2*(n+1)) → Rat) :
    sumListRat f (rows (2*(n+1))) =
      sumListRat (fun x => sumListRat (fun a => sumListRat (fun b =>
        f (appendTwo x a b)) alphabet) alphabet) (rows (2*n)) := by
  change sumListRat f (rows (2*n+1+1)) = _
  rw [rows,sumListRat_flatMap,rows,sumListRat_flatMap]
  simp only [sumListRat_map,appendTwo]

theorem words_add (f : Word (2*(n+1)) → Rat) :
    sumListRat f (allWords (2*(n+1))) =
    sumListRat (fun x =>
      (f (appendBit x false false) + f (appendBit x true false)) +
      (f (appendBit x false true) + f (appendBit x true true))) (allWords (2*n)) := by
  change sumListRat f (allWords (2*n+1+1)) = _
  rw [allWords,allWords]
  simp only [sumListRat_append,sumListRat_map,sumListRat_add,appendBit]

def entry (t : Metric) (w : Penalty) (a b : Bool) (i j : Bool) :=
  t (a,i) * t (b,j) * w (a,i) (b,j)

def matrix (t : Metric) (w : Penalty) (a b : Bool) :=
  entry t w a b false false + entry t w a b false true +
    entry t w a b true false + entry t w a b true true

theorem group_four (t : Metric) (w : Penalty) (g : Bool → Bool → Rat) (z : Rat) :
    sumListRat (fun a => sumListRat (fun b => (z * t a * t b) * w a b * g a.1 b.1)
        alphabet) alphabet =
      (z * matrix t w false false * g false false + z * matrix t w true false * g true false) +
      (z * matrix t w false true * g false true + z * matrix t w true true * g true true) := by
  simp only [matrix,entry,alphabet,sumListRat]
  grind

/-- All marks summed out. A factor depending arbitrarily on the bit
word, in particular its two split counts, may be retained. -/
theorem marginal (t : Metric) (w : Penalty) (f : Word (2*n) → Rat) :
    sumListRat (fun x => cost t x * (pairs w x * f (bits x))) (rows (2*n)) =
      sumListRat (fun x => pairs (matrix t w) x * f x) (allWords (2*n)) := by
  induction n with
  | zero =>
    have he : bits (n:=0) Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    have hc : cost t (n:=0) Fin.elim0=1 := by
      have ho : ∀ c, occ (n:=0) Fin.elim0 c=0 := fun _ => rfl
      rw [cost]; simp only [ho,Rat.pow_zero,Rat.one_mul]
    rw [rows,allWords,sumListRat,sumListRat,he,hc,Rat.one_mul]; rfl
  | succ n ih =>
    rw [rows_add,words_add]
    let g (x : Word (2*n)) := fun a b => f (appendBit x a b)
    let u := matrix t w
    let h (x : Word (2*n)) :=
      (u false false*g x false false + u true false*g x true false) +
      (u false true*g x false true + u true true*g x true true)
    apply Eq.trans _ ((ih h).trans ?_)
    · apply sumListRat_congr
      intro x _
      have hm := group_four t w (g (bits x)) (cost t x*pairs w x)
      apply Eq.trans _ (hm.trans ?_)
      · apply sumListRat_congr; intro a _
        apply sumListRat_congr; intro b _
        rw [pairs_color]
        simp only [g,appendTwo,cost_push,bits_push,appendBit]; grind
      · unfold h u; grind
    · apply sumListRat_congr
      intro x _
      simp only [h,u,g,pairs_bits]; grind

end Sampling
end Profiles
end VariableTree
