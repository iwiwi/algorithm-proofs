module

public import RangeMode.AgWriteLoop

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Ladder

def listCells (xs : List Nat) : Mem := fun i => nth xs i

def Produces {I : Type} (e : Env I) (xs : I → List Nat) (t s : I → Nat) :=
  Writes e (fun i => (xs i).length) (fun i => listCells (xs i)) t s

theorem listCells_append (xs ys : List Nat) :
    Thin.append xs.length (listCells xs) (listCells ys)=listCells (xs++ys) := by
  funext j; unfold Thin.append listCells nth
  split
  · rw [List.getElem?_append_left (by assumption)]
  rw [List.getElem?_append_right (by omega)]

theorem listCells_flat (n : Nat) (f : Rows) :
    concat (fun j => (f j).length) (fun j => listCells (f j)) n=listCells (flat n f) := by
  induction n with
  | zero =>
    funext j; simp [concat,listCells,nth,flat]
  | succ n ih =>
    rw [concat,ih,← flat_length n f,listCells_append]
    simp only [flat,List.range_succ,List.flatMap_append,List.flatMap_singleton]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {x y : I → List Nat}
  {n m z s t u : I → Nat} {v : I → Rows} {τ : I → Tape}

theorem Cached.list (p : Cached e (fun i => (x i).length) (fun i => listCells (x i))) :
    RandomList e x :=
  ⟨p.length,⟨fun hf hj hi => (p.pull hf).at (r:=fun _ => nth (x _)) hj hi⟩⟩

theorem RandomList.produce (p : RandomList e x) : Produces e x (fun i => (x i).length) s :=
  Writes.constant p.1 p.2

theorem Produces.pull (p : Produces e x t s) (hf : Refines e g f) :
    Produces g (fun j => x (f j)) (fun j => t (f j)) (fun j => s (f j)) :=
  Writes.pull p hf

theorem Produces.congr (p : Produces e x t s) (he : ∀ i, x i=y i) : Produces e y t s :=
  funext he ▸ p

theorem Produces.mono (p : Produces e x t s) (ht : ∀ i, t i≤u i) : Produces e x u s :=
  Writes.mono p ht

theorem Produces.atTime (p : Produces e x t s) (D : Nat) (ht : ∀ i, t i+1≤D*(u i+1)) :
    Produces e x u s := Writes.atTime p D ht

theorem Produces.append (p : Produces e x t s) (q : Produces e y u s) :
    Produces e (fun i => x i++y i) (fun i => t i+u i) s := by
  unfold Produces at *
  simpa only [listCells_append,List.length_append] using p.append q

theorem Produces.flat (hn : Know e n)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Produces g (fun i => v (f i) (j i)) (fun i => τ (f i) (j i)) (fun i => s (f i))) :
    Produces e (fun i => AG.flat (n i) (v i)) (fun i => n i+total (n i) (τ i)) s := by
  have h : Pieces e n (fun i j => (v i j).length) (fun i j => listCells (v i j)) τ s :=
    fun _ _ _ _ => row
  unfold Produces
  simpa only [listCells_flat,flat_length] using h.concat hn

end RangeMode.AG
