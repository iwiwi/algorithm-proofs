module
public import Reach.ConcreteRows

@[expose] public section

/-! Compute new signed triples from the input list, the two
boundary orders and the start of a temporary address space. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def slices (c : Frame Nat) (l : List Arc) := clean (ranges c l)

theorem packed (g : Drawn c T E) (h : Cert E (graph l) T) (f : ∀ x, T x → x < a) :
    Packed c T E a (slices c l) (field c l) := by
  have p := filter_plan (plan g h)
  refine ⟨nonempty_cells _,p,?_,
    Assembly.encode (indexing g.toFitted p f (field c l)) h (field_ok g l) ?_⟩
  · have := p.targets
    have := stock_size (nonempty_cells (ranges c l))
    unfold slices; omega
  intro x y
  exact (wired _ _ _).trans (p.exact x y)

def dense (c : Frame Nat) (l : List Arc) (a : Nat) :=
  Contours.emit c (slices c l) a (field c l)

theorem compute (g : Drawn c T E) (h : Cert E (graph l) T) (f : ∀ x, T x → x < a) :
    let A := dense c l a
    A.length ≤ budget (total c) ∧ limited T a (total c) A ∧ Cert E (graph A) T := by
  have p := packed g h f
  exact ⟨size p,endpoints g.toFitted p,by
    dsimp only [dense]
    rw [materialize g.toFitted p.table]
    exact p.cert⟩

end Reach.Code
