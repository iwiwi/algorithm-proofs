module

public import Interval.LiveRoutes

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
open OrderedKeys (Token Tree)
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {s : Spine τ} {u v : Book τ}

abbrev Alloc (h : Heap τ) (n : Nat) (b : Book τ) :=
  Run h (5*n) (fun g => B g b)

def constructing {h : Heap τ} {s : Spine τ} (w : Params) (z : Fence τ)
    (t : Tree τ) (xs : Pool τ.T) (p : P h s) :
    let a := build w z t xs s
    Alloc h a.heap a.patch := by
  cases xs with
  | nil => cases t <;> exact .pure (B.reusing p)
  | cons i is =>
    cases t with
    | empty => exact .pure (B.single h i)
    | node _ x l r =>
      let ⟨_,a,left⟩ := constructing w z l (lower x (i::is)) p.left
      let ⟨_,b,right⟩ := constructing w (some x) r (upper x (i::is)) (p.right.up a)
      let both := a.add b
      let l' := (build w z l (lower x (i::is)) s.left).patch
      let r' := (build w (some x) r (upper x (i::is)) s.right).patch
      let ⟨_,c,y⟩ := fresh w (bound z) (p.page.up both) l'.top r'.top (combineStarts x l' r').tall
      rw [build]
      exact (forking x y (left.up (b.add c)) (right.up c)).pre (both.add c)
        (by dsimp only [l',r']; omega)

def relaying {h : Heap τ} {s : Spine τ} {u : Book τ} (w : Params) (z : Fence τ)
    (path : Path) (t : Tree τ) (p : B h u) (q : P h s) :
    let a := relocate w z path t u s
    Alloc h a.heap a.patch := by
  cases path with
  | nil => exact constructing w z t u.bag.jobs q
  | cons dir path =>
    cases t with
    | empty => cases dir <;> exact .pure p
    | node _ x l r =>
      cases dir with
      | true =>
        let ⟨_,e,b⟩ := relaying w z path l p.left q.left
        rw [relocate]
        exact (forking x (p.table.up e) b (p.right.up e)).pre e (by dsimp only; omega)
      | false =>
        let ⟨_,e,b⟩ := relaying w (some x) path r p.right q.right
        rw [relocate]
        exact (forking x (p.table.up e) (p.left.up e) b).pre e (by dsimp only; omega)

def relinking {old : Book τ} (w : Params) (z : Fence τ) (x : Token τ)
    (p : B h old) (q : P h s) (a : B h u) (b : B h v) (y : Point τ) :
    let page := editPage w (bound z) old.top.table s.top u.top v.top y (combineStarts x u v).tall
    Alloc h (1+page.heap) (.fork x page.page u v) := by
  let ⟨_,i,g⟩ := edit w (bound z) p.table q.page u.top v.top y (combineStarts x u v).tall
  exact (forking x g (a.up i) (b.up i)).pre i (by omega)

def revising {h : Heap τ} {s : Spine τ} {u : Book τ} (w : Params) (z : Fence τ)
    (i : Job τ.T) (t : Tree τ) (p : B h u) (q : P h s) :
    let a := revise w z i t u s
    Alloc h a.heap a.patch := by
  cases t with
  | empty => exact .pure (B.reusing (P.empty h))
  | node _ x l r =>
    rw [revise]
    split
    · let ⟨_,e,a⟩ := revising w z i l p.left q.left
      let y := u.right.top.read (revise w z i l u.left s.left).terminal
      exact (relinking w z x (p.up e) (q.up e) a (p.right.up e) y.last).pre e
        (by simp only [recombine,y]; omega)
    · let ⟨_,e,a⟩ := revising w (some x) i r p.right q.right
      let y := (revise w (some x) i r u.right s.right).terminal
      exact (relinking w z x (p.up e) (q.up e) (p.left.up e) a y).pre e
        (by simp only [recombine,y]; omega)

/-- The result decodes from h and the writes to h alone. -/
def sweeping {h : Heap τ} {s : Spine τ} (t : Tree τ) (old : Book τ) (p : P h s) :
    let a := sweep t old s
    Alloc h a.cost a.patch := by
  cases t with
  | empty =>
    rw [sweep]
    split
    · exact .pure (B.single h _)
    · exact .pure (B.reusing p)
  | node _ x l r =>
    rw [sweep]
    split
    · exact .pure (B.reusing p)
    · let ⟨_,i,a⟩ := sweeping l old.left p.left
      let ⟨_,j,b⟩ := sweeping r old.right (p.right.up i)
      let ⟨_,m,y⟩ := copying old.top.table (p.page.up (i.add j))
      exact (forking x y (a.up (j.add m)) (b.up m)).pre ((i.add j).add m)
        (by dsimp only; omega)

end RAM
end Interval.Live
