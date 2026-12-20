module

public import Lift.Marked

/-! # Counting holes on the two sides of a matching -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


variable {n : Nat}

def hole (x y : Word n) : Word n := fun i => !x i && y i

theorem holes_eq (x y : Word n) (h : Under x y) : weight (hole x y) + weight x = weight y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : Under (initWord x) (initWord y) := fun i => h _
    have he := ih _ _ hs
    have hl := h (Fin.last n)
    rw [weight_last,weight_last x,weight_last y]
    rw [show initWord (hole x y)=hole (initWord x) (initWord y) by rfl]
    unfold hole
    unfold hole at he
    revert hl
    cases x (Fin.last n) <;> cases y (Fin.last n) <;> simp <;> omega

theorem count_gaps (x y : Word n) (h : Under x y) :
    weight (hole x y) = weight y-weight x := by have := holes_eq x y h; omega

def lows (x y : Word n) := pack x (hole x y)
def highs (x y : Word n) := pack y (hole x y)

theorem low_color (x y : Word n) (h : Under x y) :
    occ (lows x y) (false,true) = weight y-weight x ∧ occ (lows x y) (true,true) = 0 := by
  rw [← count_gaps x y h]
  have he : (fun i => lows x y i == (false,true)) = hole x y := by
    funext i; simp [lows,pack,hole]; cases x i <;> cases y i <;> decide
  have hf : (fun i => lows x y i == (true,true)) = zeroWord n := by
    funext i; simp [lows,pack,hole,zeroWord]; grind
  rw [occ,occ,he,hf,weight]; simp [weight,zeroWord]

theorem high_color (x y : Word n) (h : Under x y) :
    occ (highs x y) (false,true) = 0 ∧ occ (highs x y) (true,true) = weight y-weight x := by
  rw [← count_gaps x y h]
  have he : (fun i => highs x y i == (true,true)) = hole x y := by
    funext i; simp [highs,pack,hole]; cases x i <;> cases y i <;> decide
  have hf : (fun i => highs x y i == (false,true)) = zeroWord n := by
    funext i; simp [highs,pack,hole,zeroWord]
    cases y i <;> simp
  rw [occ,occ,hf,he]; simp [weight,zeroWord]

def mixedMarked (c d : Color) : Bool := (c.2 || d.2) && (c.1 != d.1)
def pureMarked (c d : Color) : Bool := (c.2 || d.2) && (c.1 == d.1)
def toll (v w : Rat) (c d : Color) : Rat :=
  (if mixedMarked c d then v else 1)*(if pureMarked c d then w else 1)

theorem toll_nn {v w : Rat} (hv : 0 ≤ v) (hw : 0 ≤ w) (c d : Color) : 0 ≤ toll v w c d := by
  apply rat_mul_nonneg <;> split <;> first | exact hv | exact hw | decide

def flags (t : Color → Color → Bool) (x : Row (2*n)) : Word n :=
  fun i => t (x (aPos i)) (x (bPos i))

theorem flags_last (t : Color → Color → Bool) (x : Row (2*(n+1))) :
    weight (flags t x) = weight (flags t (before x)) +
      if t (penultimate x) (lastSlot x) then 1 else 0 := by
  rw [weight_last]; rfl

theorem toll_count (x : Row (2*n)) (v w : Rat) :
    pairs (toll v w) x = v^weight (flags mixedMarked x) * w^weight (flags pureMarked x) := by
  induction n with
  | zero =>
    rw [pairs,show weight (flags mixedMarked x)=0 by rfl,show weight (flags pureMarked x)=0 by rfl,
      Rat.pow_zero,Rat.pow_zero,Rat.mul_one]
  | succ n ih =>
    rw [pairs,ih,flags_last,flags_last pureMarked x,toll]
    cases mixedMarked (penultimate x) (lastSlot x) <;>
      cases pureMarked (penultimate x) (lastSlot x) <;> simp [Rat.pow_succ] <;> grind

theorem flags_low (π : Shuffle (2*n)) (x y : Word (2*n)) (h : Under x y) :
    flags mixedMarked (lows x y ∘ π) = lowMask π x y ∧
    flags pureMarked (lows x y ∘ π) = hole (rightHalf (x ∘ π)) (rightHalf (y ∘ π)) := by
  constructor <;> funext i <;>
    simp only [flags,mixedMarked,pureMarked,lows,pack,hole,lowMask,mixed,lo_eq,hi_eq,first,second,
      Function.comp_apply] <;>
    have ha := h (π (aPos i)) <;> have hb := h (π (bPos i)) <;>
    revert ha hb <;> cases x (π (aPos i)) <;> cases x (π (bPos i)) <;>
      cases y (π (aPos i)) <;> cases y (π (bPos i)) <;> decide

theorem flags_high (π : Shuffle (2*n)) (x y : Word (2*n)) (h : Under x y) :
    flags mixedMarked (highs x y ∘ π) = highMask π x y ∧
    flags pureMarked (highs x y ∘ π) = hole (leftHalf (x ∘ π)) (leftHalf (y ∘ π)) := by
  constructor <;> funext i <;>
    simp only [flags,mixedMarked,pureMarked,highs,pack,hole,highMask,mixed,lo_eq,hi_eq,first,second,
      Function.comp_apply] <;>
    have ha := h (π (aPos i)) <;> have hb := h (π (bPos i)) <;>
    revert ha hb <;> cases x (π (aPos i)) <;> cases x (π (bPos i)) <;>
      cases y (π (aPos i)) <;> cases y (π (bPos i)) <;> decide

theorem low_targets (π : Shuffle (2*n)) (x y : Word (2*n)) :
    targets (leftHalf (x ∘ π)) (intersect (rightHalf (x ∘ π)) (leftHalf (y ∘ π))) =
      weight (lowMask π x y) := by
  unfold targets
  congr 1; funext i
  simp only [intersect,lowMask,mixed,lo_eq,hi_eq]
  cases first (x ∘ π) i <;> cases second (x ∘ π) i <;>
    cases first (y ∘ π) i <;> cases second (y ∘ π) i <;> decide

theorem high_sources (π : Shuffle (2*n)) (x y : Word (2*n)) :
    sources (unite (leftHalf (y ∘ π)) (rightHalf (x ∘ π))) (rightHalf (y ∘ π)) =
      weight (highMask π x y) := by
  unfold sources
  congr 1; funext i
  simp only [unite,highMask,mixed,lo_eq,hi_eq]
  cases first (x ∘ π) i <;> cases second (x ∘ π) i <;>
    cases first (y ∘ π) i <;> cases second (y ∘ π) i <;> decide

end Sampling
end Profiles
end VariableTree
