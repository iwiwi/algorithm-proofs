module

public import Interval.DirectRevise

@[expose] public section

/-!
One spatial insertion either expands one gap or triggers one median rebuild.
The same path in both trees identifies the changed region. Count live
jobs once across disjoint batches, including a possible floor token.
-/
namespace Interval.Direct
open OrderedKeys (Tree Token)

variable {τ : Domain}

abbrev Path := List Bool

def path (key : Token τ) : Tree τ → Path
  | .empty => []
  | .node n y l r =>
    if key < y then
      if 4*(l.size+1) > 3*(n+1) then [] else true :: path key l
    else
      if 4*(r.size+1) > 3*(n+1) then [] else false :: path key r

inductive Changes : Tree τ → Tree τ → Path → Nat → Prop where
  | here (t t' : Tree τ) : Changes t t' [] t.elements.length
  | left {m n k : Nat} {x : Token τ} {l l' r : Tree τ} {a : Path} :
      Changes l l' a k → Changes (.node m x l r) (.node n x l' r) (true :: a) k
  | right {m n k : Nat} {x : Token τ} {l r r' : Tree τ} {a : Path} :
      Changes r r' a k → Changes (.node m x l r) (.node n x l r') (false :: a) k

def affected : Path → Tree τ → Pool τ.T → Nat
  | [], _, p => p.length
  | true :: a, .node _ x l _, p => affected a l (lower x p)
  | false :: a, .node _ x _ r, p => affected a r (upper x p)
  | _ :: _, .empty, _ => 0

variable {X : Times τ} {z : Fence τ} {p : Pool τ.T} {t t' : Tree τ} {a : Path} {k : Nat}

theorem path_changes (key : Token τ) (t : Tree τ) :
    Changes t (t.insert key).tree (path key t) (t.insert key).moved.length := by
  induction t with
  | empty => exact Changes.here _ _
  | node m y l r il ir =>
    rw [Tree.insert, path]
    split
    · split
      · exact Changes.here _ _
      · exact .left il
    · split
      · exact Changes.here _ _
      · exact .right ir

theorem Region.count (h : Region X z t p) : p.length ≤ t.elements.length + 1 := by
  induction t generalizing z p with
  | empty =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons i is =>
      rw [h.single (List.mem_cons_self ..)]
      exact Nat.le_refl _
  | node m x l r il ir =>
    have := il h.left
    have := ir h.right
    have := parts_size x p
    rw [Tree.elements, List.length_append, List.length_cons]
    omega

theorem Changes.length (h : Changes t t' a k) : a.length ≤ t.height := by
  induction h with
  | here => exact Nat.zero_le _
  | left _ ih | right _ ih => rw [List.length_cons,Tree.height]; omega

theorem Changes.charge (h : Changes t t' a k) (region : Region X z t p) :
    affected a t p ≤ k + 1 := by
  induction h generalizing z p with
  | here => exact region.count
  | left _ ih => exact ih region.left
  | right _ ih => exact ih region.right

theorem affected_split (X : Times τ) (f : Fresh) (a : Path) (t : Tree τ) (p : Pool τ.T) :
    affected a t (localJobs X f p) + affected a t (older X f p) = affected a t p := by
  induction a generalizing t p with
  | nil =>
    simp only [affected, ← List.length_append]
    exact (List.filter_append_perm (fun i => f (num X i)) p).length_eq
  | cons b a ih =>
    cases t with
    | empty => cases b <;> rfl
    | node m x l r =>
      cases b
      · rw [affected,affected,affected,jobs_upper,older_upper]; exact ih _ _
      · rw [affected,affected,affected,jobs_lower,older_lower]; exact ih _ _

theorem affected_nil (a : Path) (t : Tree τ) : affected a t [] = 0 := by
  induction a generalizing t with
  | nil => rfl
  | cons b a ih =>
    cases t with
    | empty => cases b <;> rfl
    | node m x l r => cases b <;> exact ih _

end Interval.Direct
