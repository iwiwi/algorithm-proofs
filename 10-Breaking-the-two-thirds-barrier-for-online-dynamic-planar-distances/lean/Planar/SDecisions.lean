module
public import Planar.SBreaks

@[expose] public section

noncomputable section
namespace Planar.SCPU.Profile
open Cell QCircuit Reporting Credit
open scoped Classical
variable (a : Profile) (t : a.Offset) (h : a.L ≠ [])

def leaf (l : Nat) := pair (nat (a.e (a.best t h l))) nil
def tree : Nat → Nat → Nat → Cell
  | 0,l,_ => a.leaf t h l
  | k+1,l,r =>
    if a.split t h l r (k+1) then
      pair nil (pair (tree k l ((l+r)/2)) (tree k ((l+r)/2) r))
    else a.leaf t h l

def picked (i : Nat) : Nat → Nat → Nat → a.A
  | 0,l,_ => a.best t h l
  | k+1,l,r =>
    if a.split t h l r (k+1) then
      if i < (l+r)/2 then picked i k l ((l+r)/2) else picked i k ((l+r)/2) r
    else a.best t h l

variable (i l r k : Nat)
theorem exit (s : a.split t h l r k = false) : a.tree t h k l r = a.leaf t h l := by
  cases k <;> simp [tree,s]
theorem land (s : a.split t h l r k = false) : a.picked t h i k l r = a.best t h l := by
  cases k <;> simp [picked,s]
theorem proceed (s : a.split t h l r k = true) :
    a.tree t h k l r = pair nil (pair (a.tree t h (k-1) l ((l+r)/2))
    (a.tree t h (k-1) ((l+r)/2) r)) := by
  cases k with
  | zero => simp [split] at s
  | succ => simp [tree,s]
theorem down (s : a.split t h l r k = true) :
    a.picked t h i k l r =
      if i < (l+r)/2 then a.picked t h i (k-1) l ((l+r)/2)
      else a.picked t h i (k-1) ((l+r)/2) r := by
  cases k with
  | zero => simp [split] at s
  | succ => simp [picked,s]

theorem decide_split : (a.tree t h k l r).head.nilp = a.split t h l r k := by
  cases b : a.split t h l r k with
  | false => rw [a.exit t h _ _ _ b];rfl
  | true => rw [a.proceed t h _ _ _ b];rfl

theorem valid (fit : a.fits t) (lo : l ≤ i) (hi : i < r) (bound : r ≤ a.n)
    (depth : r-l ≤ 2^k) :
    a.picked t h i k l r ∈ a.L ∧ a.value t i = min a.cap (a.cost t i (a.picked t h i k l r)) := by
  induction k generalizing l r with
  | zero =>
    rw [Nat.pow_zero] at depth
    have eq : l = i := by omega
    subst l
    exact ⟨a.best_mem i t h,a.value_of _ _ _ (a.best_mem i t h) (fun y => a.best_le y i t h fit)⟩
  | succ k ih =>
    rw [Nat.pow_succ] at depth
    rw [picked]
    split
    · split
      · exact ih _ _ lo (by omega) (by omega) (by omega)
      · exact ih _ _ (by omega) hi bound (by omega)
    · rename_i q
      refine ⟨a.best_mem l t h,a.value_of _ _ _ (a.best_mem l t h) ?_⟩
      intro y m
      by_cases same : i = l
      · subst i;exact a.best_le y l t h fit m
      have w : a.whole t h l r := Classical.byContradiction fun no =>
        q (decide_eq_true ⟨Nat.succ_pos _,by omega,no⟩)
      exact (a.whole_iff t _ _ h (by omega) bound).mp w y m _ lo hi

def depth := a.n.log2+1
def chart (t : a.Offset) := if h : a.L ≠ [] then a.tree t h a.depth 0 a.n else nil

theorem hit (fit : a.fits t) (m : i < a.n) :
    a.picked t h i a.depth 0 a.n ∈ a.L ∧
      a.value t i = min a.cap (a.cost t i (a.picked t h i a.depth 0 a.n)) :=
  a.valid t h i _ _ _ fit (Nat.zero_le _) m (Nat.le_refl _)
    (by rw [Nat.sub_zero];exact Nat.le_of_lt (Nat.lt_log2_self))

end Planar.SCPU.Profile
