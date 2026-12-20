module

public import Interval.Owner

@[expose] public section

/-!
In a frame every region stores a mask and the complete transition of
its prefix. The older prefix can be reused when the batch is empty.
Spatial reconstruction can forget anchors below a retained table.
-/
namespace Interval.Direct
open OrderedKeys (Token Tree)
open Rope (Full)

variable {τ : Domain}

inductive IndexTree (τ : Domain) where
  | empty
  | node (page : Rope τ) (left right : IndexTree τ)
deriving Inhabited

def IndexTree.top : IndexTree τ → Rope τ
  | .empty => .run none
  | .node g .. => g

def IndexTree.left : IndexTree τ → IndexTree τ
  | .empty => .empty
  | .node _ l _ => l

def IndexTree.right : IndexTree τ → IndexTree τ
  | .empty => .empty
  | .node _ _ r => r

structure Book (τ : Domain) where
  mask : IndexTree τ
  full : IndexTree τ
  bag : Owner τ
deriving Inhabited

def Book.top (u : Book τ) : Table τ := ⟨u.mask.top, u.full.top⟩
def Book.left (u : Book τ) : Book τ := ⟨u.mask.left, u.full.left, u.bag.left⟩
def Book.right (u : Book τ) : Book τ := ⟨u.mask.right, u.full.right, u.bag.right⟩

def Book.fork (v : Table τ) (l r : Book τ) : Book τ :=
  ⟨.node v.mask l.mask r.mask, .node v.full l.full r.full, .pair l.bag r.bag⟩

def Book.single (v : Table τ) (i : Job τ.T) : Book τ :=
  ⟨.node v.mask .empty .empty,.node v.full .empty .empty,.one i⟩

def reuse (s : IndexTree τ) : Book τ := ⟨.empty,s,.empty⟩

def Index (X : Times τ) (z : Fence τ) : Tree τ → Pool τ.T → IndexTree τ → Prop
  | .empty, p, s => Full X (Point.val X (bound z)) (scan (image X p)) s.top
  | .node _ x l r, p, s =>
    Full X (Point.val X (bound z)) (scan (image X p)) s.top ∧
      Index X z l (lower x p) s.left ∧ Index X (some x) r (upper x p) s.right

def Anchors (X : Times τ) (f : Fresh) (p : Pool τ.T) :=
  (image X (localJobs X f p)).map Job.r

structure Within (L A : List Nat) : Prop where
  keep : L ⊆ A
  size : L.length ≤ A.length

noncomputable abbrev bank (X : Times τ) (z : Fence τ) (p : Pool τ.T) (A : List Nat) :=
  Fast.bank ((bound z).val X) (image X p) A

structure Local (X : Times τ) (z : Fence τ) (t : Tree τ) (p : Pool τ.T) (f : Fresh)
    (u : Book τ) (A : List Nat) : Prop where
  above : ∀ a ∈ A, (bound z).val X ≤ a
  contains : Within (Anchors X f p) A
  data : DataOK X (Point.val X (bound z)) (image X p) f A u.top
  payload : Owner.Fits t (localJobs X f p) u.bag

def Layer (X : Times τ) (z : Fence τ) :
    Tree τ → Pool τ.T → Fresh → Book τ → List Nat → Nat → Prop
  | .empty, p, f, u, A, c => Local X z .empty p f u A ∧ c = bank X z p A
  | .node m x l r, p, f, u, A, c =>
    Local X z (.node m x l r) p f u A ∧
      ∃ L R cl cr, Layer X z l (lower x p) f u.left L cl ∧
        Layer X (some x) r (upper x p) f u.right R cr ∧
        Within (L ++ R) A ∧ c = cl + cr + bank X z p A

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ} {m c : Nat}
  {p : Pool τ.T} {f : Fresh} {s : IndexTree τ} {u : Book τ} {A D E : List Nat}

theorem Within.refl (A : List Nat) : Within A A := ⟨List.Subset.refl _, Nat.le_refl _⟩

theorem Within.trans (a : Within A D) (b : Within D E) : Within A E :=
  ⟨List.Subset.trans a.keep b.keep, Nat.le_trans a.size b.size⟩

theorem Within.append {B : List Nat} (a : Within A D) (b : Within B E) :
    Within (A ++ B) (D ++ E) :=
  ⟨fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (fun m => a.keep m)
    (fun m => b.keep m)), by rw [List.length_append,List.length_append]; exact Nat.add_le_add a.size b.size⟩

theorem anchors_length (X : Times τ) (f : Fresh) (p : Pool τ.T) :
    (Anchors X f p).length = (localJobs X f p).length := by simp [Anchors]

theorem anchors_parts (X : Times τ) (f : Fresh) (x : Token τ) (o : InOrder p) :
    Anchors X f (lower x p) ++ Anchors X f (upper x p) = Anchors X f p := by
  unfold Anchors
  rw [← List.map_append, ← image_append, local_parts o]

theorem Index.root (e : Index X z t p s) :
    Full X (Point.val X (bound z)) (scan (image X p)) s.top := by
  cases t
  · exact e
  · exact e.1

theorem Index.left (e : Index X z (.node m x l r) p s) :
    Index X z l (lower x p) s.left := e.2.1

theorem Index.right (e : Index X z (.node m x l r) p s) :
    Index X (some x) r (upper x p) s.right := e.2.2

theorem full_empty (X : Times τ) (B : Nat) : Full X B (scan []) (.run none) :=
  ⟨fun _ => none, .run (by omega) True.intro (fun _ _ _ => rfl), fun _ _ => rfl⟩

theorem Index.empty (X : Times τ) (z : Fence τ) (t : Tree τ) :
    Index X z t [] .empty := by
  induction t generalizing z with
  | empty => exact full_empty ..
  | node _ _ _ _ il ir => exact ⟨full_empty .., il _, ir _⟩

theorem Layer.here (e : Layer X z t p f u A c) : Local X z t p f u A := by
  cases t <;> exact e.1

theorem Layer.index (e : Layer X z t p f u A c) : Index X z t p u.full := by
  induction t generalizing z p u A c with
  | empty => exact e.here.data.index
  | node m x l r il ir =>
    have read := e.here.data.index
    obtain ⟨_, _, _, _, _, le, re, _⟩ := e
    exact ⟨read, il le, ir re⟩

theorem bank_le (X : Times τ) (z : Fence τ) (p : Pool τ.T) (A : List Nat) :
    bank X z p A ≤ 8*A.length := by
  unfold bank Fast.bank slack
  rw [show (imageOf (image X p) A).length = A.length from List.length_map _]
  omega

theorem Layer.bound (e : Layer X z t p f u A c) :
    c ≤ 8*(t.height+1)*A.length := by
  have h := bank_le X z p A
  induction t generalizing z p u A c with
  | empty =>
    rw [e.2, Tree.height]; exact h
  | node m x l r il ir =>
    obtain ⟨_, L, R, cl, cr, a, b, cap, eq⟩ := e
    have lh := il a (bank_le ..)
    have rh := ir b (bank_le ..)
    let v := (Tree.node m x l r).height
    have Lcap := Nat.le_trans lh (Nat.mul_le_mul_right L.length
      (Nat.mul_le_mul_left 8 (show l.height+1 ≤ v by unfold v; rw [Tree.height]; omega)))
    have Rcap := Nat.le_trans rh (Nat.mul_le_mul_right R.length
      (Nat.mul_le_mul_left 8 (show r.height+1 ≤ v by unfold v; rw [Tree.height]; omega)))
    have both := Nat.mul_le_mul_left (8*v) cap.size
    rw [List.length_append, Nat.mul_add] at both
    change c ≤ 8*(v+1)*A.length
    rw [Nat.mul_succ, Nat.add_mul]
    omega

end Interval.Direct
