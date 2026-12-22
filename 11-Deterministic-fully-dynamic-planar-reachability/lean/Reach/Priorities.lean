module
public import Reach.Earliest

@[expose] public section

/-! Traverse the list of arcs in the forward or reverse direction.
Any subset of targets can be used for initializing the work list. -/
namespace Reach.Brush
open Sparse Contours Signs
variable {V : Type} {E : Rel V} {x y : V}

def rev (E : Rel V) : Rel V := fun x y => E y x

theorem turn (r : Path E x y) : Path (rev E) y x := by
  induction r with
  | nil => exact .nil
  | step _ e ih => exact (Path.edge (E:=rev E) e).trans ih

theorem inverse : Path (rev E) y x ↔ Path E x y :=
  ⟨fun e => turn e,fun e => turn e⟩

def swap (a : Arc) : Arc := (a.2.1,a.1,a.2.2)

theorem edges_rev (l : List Arc) :
    plain (graph (l.map swap)) = rev (plain (graph l)) := by
  funext x y
  apply propext
  simp only [rev,Sparse.proj,List.mem_map]
  constructor
  · rintro ⟨_,⟨u,v,b⟩,m,r⟩
    simp only [swap,Prod.mk.injEq] at r
    obtain ⟨rfl,rfl,rfl⟩ := r
    exact ⟨_,m⟩
  rintro ⟨b,m⟩
  exact ⟨_,_,m,rfl⟩

def forward (l : List Arc) (starts : List (Nat × Nat)) :=
  Brush.run (load l).adj l.length starts

def backward (l : List Arc) (starts : List (Nat × Nat)) :=
  forward (l.map swap) starts

def expense (l : List Arc) (starts : List (Nat × Nat)) :=
  (load l).pushes + starts.length + (forward l starts).spent

def rExpense (l : List Arc) (starts : List (Nat × Nat)) :=
  l.length + expense (l.map swap) starts

theorem propagate (l : List Arc) {A : List (Nat × Nat)} (h : ordered A) :
    expense l A ≤ 4*l.length + 2*A.length ∧
    First (plain (graph l)) A (forward l A).owner := by
  obtain ⟨k,e⟩ := correct (adj := (load l).adj) (fun x => ((valid l).2 x).mpr) (charge l).2 h
  rw [edges] at e
  change (forward l A).spent ≤ _ at k
  exact ⟨by unfold expense; have := (charge l).1; omega,e⟩

theorem retrieve (l : List Arc) {A : List (Nat × Nat)} (h : ordered A) :
    rExpense l A ≤ 5*l.length + 2*A.length ∧
    First (rev (plain (graph l))) A (backward l A).owner := by
  obtain ⟨k,e⟩ := propagate (l.map swap) h
  rw [List.length_map] at k
  rw [edges_rev] at e
  exact ⟨by unfold rExpense; omega,e⟩

end Reach.Brush
