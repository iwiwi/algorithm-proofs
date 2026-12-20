module

public import Lift.Product

/-! # Factoring a product by the three pair types -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n : Nat}

abbrev Binary := Bool → Bool → Rat
def meanMixed (w : Binary) := (w false true + w true false)/2
def symm (w : Binary) : Binary := fun a b => if a=b then w a b else meanMixed w

def reading (x : Word (2*n)) := weight (leftHalf x)
def delta (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 1 else 0)
def small (a b : Bool) : Nat := if a && b then 1 else 0

theorem app_read (x : Word (2*n)) (a b : Bool) :
    reading (appendBit x a b) = reading x + small a b := by
  rw [reading,appendBit,leftHalf_snoc2,weight_snoc]; rfl

theorem app_size (x : Word (2*n)) (a b : Bool) :
    weight (appendBit x a b) = weight x + delta a b := by
  rw [appendBit,weight_snoc,weight_snoc,Nat.add_assoc]; rfl

def recur (w : Binary) (f : Nat → Nat → Rat) (k i : Nat) :=
  w false false * f k i + (w false true+w true false) * f (k+1) i +
    w true true * f (k+2) (i+1)

theorem peel (w : Binary) (f : Nat → Nat → Rat) :
    sumListRat (fun x => pairs w x * f (weight x) (reading x)) (allWords (2*(n+1))) =
      sumListRat (fun x => pairs w x * recur w f (weight x) (reading x)) (allWords (2*n)) := by
  rw [words_add]
  apply sumListRat_congr
  intro x _
  simp only [pairs_bits,app_read,app_size,recur]
  change (pairs w x*w false false*f (weight x) (reading x) +
      pairs w x*w true false*f (weight x+1) (reading x)) +
    (pairs w x*w false true*f (weight x+1) (reading x) +
      pairs w x*w true true*f (weight x+2) (reading x+1)) = _
  grind

theorem sum_symmetric (w : Binary) (f : Nat → Nat → Rat) :
    sumListRat (fun x => pairs w x * f (weight x) (reading x)) (allWords (2*n)) =
      sumListRat (fun x => pairs (symm w) x * f (weight x) (reading x)) (allWords (2*n)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [peel,peel,ih]
    have he : recur (symm w) f = recur w f := by
      funext k i
      simp only [recur,symm,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,meanMixed,Rat.div_def]
      have ha : (2:Rat)⁻¹*2=1 := by decide +kernel
      grind
    rw [he]

def mixedCount (x : Word (2*n)) := weight (mixed x)
def plainCount (x : Word (2*n)) := n-weight (rightHalf x)

theorem snoc_mixed (x : Word (2*n)) (a b : Bool) :
    mixed (appendBit x a b) = snocWord (mixed x) (a != b) := by
  funext i
  unfold mixed first second aPos bPos appendBit snocWord
  by_cases h : i.val < n
  · simp only [show Nat.mul 2 n = 2*n from rfl,h,show 2*i.val < 2*n by omega, show 2*i.val < 2*n+1 by omega,
      show 2*i.val+1<2*n by omega, show 2*i.val+1 < 2*n+1 by omega, ↓reduceDIte]
  · have he : i.val=n := by omega
    simp [he]

theorem mixed_eq (x : Word (2*n)) : mixedCount x + 2*reading x = weight x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨y,a,b,he⟩ : ∃ y a b, x=appendBit (n:=n) y a b :=
      ⟨_,_,_,snoc2_decomp x⟩
    subst x
    rw [app_size,app_read,mixedCount,snoc_mixed,weight_snoc]
    have hh := ih y; unfold mixedCount at hh
    cases a <;> cases b <;> simp [delta,small] <;> omega

theorem plain_eq (x : Word (2*n)) : plainCount x + weight x = n + reading x := by
  have h := weight_leftHalf_add_rightHalf x
  have := weight_le _ (rightHalf x)
  unfold plainCount reading; omega

theorem balanced (w : Binary) (x : Word (2*n)) :
    pairs (symm w) x = (w false false)^(plainCount x) *
      (meanMixed w)^(mixedCount x) * (w true true)^(reading x) := by
  induction n with
  | zero =>
    have he : plainCount x=0 := rfl
    have hf : mixedCount x=0 := rfl
    have hg : reading x=0 := rfl
    rw [pairs,he,hf,hg,Rat.pow_zero,Rat.pow_zero,Rat.pow_zero,Rat.one_mul,Rat.one_mul]
  | succ n ih =>
    obtain ⟨y,a,b,he⟩ : ∃ y a b, x=appendBit (n:=n) y a b :=
      ⟨_,_,_,snoc2_decomp x⟩
    subst x
    have hu : plainCount (appendBit y a b) = plainCount y + if a || b then 0 else 1 := by
      have := plain_eq (appendBit y a b)
      rw [app_size,app_read] at this
      have := plain_eq y
      cases a <;> cases b <;> simp [small,delta] at * <;> omega
    have hv : mixedCount (appendBit y a b) = mixedCount y + if a != b then 1 else 0 := by
      rw [mixedCount,snoc_mixed,weight_snoc]; rfl
    rw [hu,hv,app_read,pairs_bits,ih]
    cases a <;> cases b <;> simp [symm,small,Rat.pow_succ] <;> grind

end Sampling
end Profiles
end VariableTree
