module

public import Lift.Mass

/-! # Permutation multiplicities for four colors -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb

namespace Profiles

namespace Sampling


/-- A bit and a mark. Marking rates will be chosen separately
on the two populations. -/
abbrev Color := Bool × Bool
abbrev Row (n : Nat) := Fin n → Color
abbrev Metric := Color → Rat
abbrev Penalty := Color → Color → Rat

variable {n : Nat}

def pack (x marks : Word n) : Row n := fun i => (x i,marks i)
def bits (x : Row n) : Word n := fun i => (x i).1
def endAt (x : Row (n+1)) := x (Fin.last n)
def front (x : Row (n+1)) : Row n := fun i => x i.castSucc
def push (x : Row n) (c : Color) : Row (n+1) :=
  fun i => if h : i.val<n then x ⟨i.val,h⟩ else c

theorem push_eq (x : Row (n+1)) : push (front x) (endAt x) = x := by
  funext i; rw [push]; split
  · rfl
  · rw [show i=Fin.last n by apply Fin.ext; simp; omega]; rfl

theorem bits_push (x : Row n) (c : Color) : bits (push x c) = snocWord (bits x) c.1 := by
  funext i; simp only [bits,push,snocWord]; split <;> rfl

theorem front_push (x : Row n) (c : Color) : front (push x c) = x := by
  funext i; simp [push,front,i.isLt]

theorem endAt_push (x : Row n) (c : Color) : endAt (push x c) = c := by
  simp [endAt,push]

def occ (x : Row n) (c : Color) : Nat := weight (fun i => x i == c)

theorem occ_comp (x : Row n) (c : Color) {π : Shuffle n} (h : π ∈ perms n) :
    occ (x ∘ π) c = occ x c :=
  weight_comp_perm h (fun i => x i == c)

theorem occ_push (x : Row n) (c d : Color) :
    occ (push x c) d = occ x d + if c==d then 1 else 0 := by
  have he : (fun i => push x c i == d) = snocWord (fun i => x i == d) (c==d) := by
    funext i; rw [push,snocWord]; split <;> rfl
  unfold occ; rw [he,weight_snoc]

def mult (x : Row n) :=
  fact (occ x (false,false)) * fact (occ x (false,true)) *
    fact (occ x (true,false)) * fact (occ x (true,true))

theorem mult_push (x : Row n) (c : Color) : mult (push x c) = occ (push x c) c * mult x := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [mult,occ_push,beq_iff_eq,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_true,and_false,↓reduceIte,Nat.add_zero,fact] <;> grind

theorem mult_step (x : Row (n+1)) : mult x = occ x (endAt x) * mult (front x) := by
  have he := mult_push (front x) (endAt x)
  rwa [push_eq] at he

def skip (p : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.val < p.val then i.castSucc else i.succ

theorem at_insert (p : Fin (n+1)) (π : Shuffle n) : insertPerm p π p = Fin.last n := by
  simp [insertPerm]

theorem after_insert (p : Fin (n+1)) (π : Shuffle n) (i : Fin n) :
    insertPerm p π (skip p i) = (π i).castSucc := by
  by_cases h : i.val < p.val
  · simp [skip,insertPerm,h]
  · simp [skip,insertPerm,h,show ¬i.val+1 < p.val by omega,show i.val+1 ≠ p.val by omega]

noncomputable def hits (x y : Row n) : Rat :=
  sumListRat (fun π => ind (x ∘ π=y)) (perms n)

theorem hits_zero {x y : Row n} (h : ¬ ∃ π ∈ perms n, x ∘ π=y) : hits x y=0 := by
  unfold hits
  rw [sumListRat_congr (g:=fun _ => (0:Rat))
    (fun π hp => ind_not (fun he => h ⟨π,hp,he⟩)),sumListRat_const,Rat.mul_zero]

theorem hit_le (x y : Row (n+1)) (p : Fin (n+1)) (π : Shuffle n) :
    ind (x ∘ insertPerm p π = y) ≤
      ind (y p = endAt x) * ind (front x ∘ π = y ∘ skip p) := by
  by_cases h : x ∘ insertPerm p π = y
  · subst y
    have ha : (x ∘ insertPerm p π) p=endAt x := by rw [Function.comp_apply,at_insert]; rfl
    have hb : front x ∘ π = (x ∘ insertPerm p π) ∘ skip p := by
      funext i; simp only [front,Function.comp_apply,after_insert]
    rw [ind_of rfl,ind_of ha,ind_of hb]; decide +kernel
  · rw [ind_not h]; exact rat_mul_nonneg (ind_nn _) (ind_nn _)

theorem hits_le (x y : Row n) : hits x y ≤ (mult x:Rat) := by
  induction n with
  | zero =>
    have h : x=y := by funext i; exact Fin.elim0 i
    subst y
    simp only [hits,perms,sumListRat,Rat.add_zero]
    exact Rat.le_trans (ind_le _) (show (1:Rat) ≤ ↑(mult x) from Rat.le_refl)
  | succ n ih =>
    by_cases he : ∃ π ∈ perms (n+1), x ∘ π=y
    · obtain ⟨π,hp,rfl⟩ := he
      let z := x ∘ π
      have hs : sumListRat (fun i => ind (z i=endAt x)) (List.finRange (n+1)) =
          (occ x (endAt x):Rat) := by
        have hc : ∀ i, ind (z i=endAt x) =
            if z i == endAt x then (1:Rat) else 0 := by intro i; simp [ind]
        simp only [hc,sumListRat_ind_eq_countP]
        exact congrArg Nat.cast (occ_comp x _ hp)
      rw [hits,perms,sumListRat_flatMap,mult_step,Rat.natCast_mul,← hs,← num_sum_right]
      apply sumListRat_mono
      intro i _
      rw [sumListRat_map]
      apply Rat.le_trans (sumListRat_mono (fun σ _ => hit_le x z i σ))
      rw [sumListRat_smul]
      exact Rat.mul_le_mul_of_nonneg_left (ih _ _) (ind_nn _)
    · rw [hits_zero he]; exact nn _

end Sampling
end Profiles
end VariableTree
