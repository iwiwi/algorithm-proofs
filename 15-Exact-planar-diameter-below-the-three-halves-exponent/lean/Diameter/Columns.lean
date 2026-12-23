module

public import Diameter.Naming
public import Diameter.Tables

@[expose] public section

/-!
# Selecting columns on one tiny piece

The common input for the rows of this piece is one record per port.
Sort the numerical columns and keep one original index from each run.
-/

namespace Diameter.RowTable

open Meter

abbrev Library := Array (Array Int)

def val (a : Library) (j i : Nat) : Int := (read (read a j).out i).out

end Diameter.RowTable

namespace Diameter.Columns

open Meter RowTable

structure Port where
  key : Nat
  first : Int
  deriving Inhabited

abbrev Ports := Array Port

def key (p : Ports) (j : Nat) := (read p j).out.key

def first (p : Ports) (j : Nat) := (read p j).out.first

def dist (a : Library) (p : Ports) (i j : Nat) := val a (key p j) i + first p j

def col (a : Library) (p : Ports) (i j : Nat) := dist a p i j - dist a p i 0

def record (a : Library) (p : Ports) (i : Nat) : Meter Numeric.Row :=
  let r := tabulate p.size (fun j => ⟨col a p i j,12⟩)
  ⟨⟨i,r.out⟩,r.work+1⟩

def records (a : Library) (p : Ports) (n : Nat) : Meter (List Numeric.Row) :=
  let r := tabulate n (record a p)
  ⟨r.out.toList,r.work+n+1⟩

def reps (a : Library) (p : Ports) (n : Nat) : Meter (List Nat) :=
  let x := records a p n
  let y := Numeric.names x.out p.size
  ⟨y.out.map (fun g => g.1.index),x.work+y.work+2*n+1⟩

def bill (m n : Nat) := 3+(8+15*m)*n + Runs.bill (1+4*m) n

variable {a : Library} {p : Ports} {n i j R U : Nat} {x : Numeric.Row}

@[simp] theorem records_len (a : Library) (p : Ports) (n : Nat) :
    (records a p n).out.length = n := by simp [records]

theorem records_mem :
    x ∈ (records a p n).out ↔ ∃ i, i < n ∧ (record a p i).out = x := by
  simp [records,tabulate,array]

theorem data (h : x ∈ (records a p n).out) (j : Nat) (inside : j < p.size) :
    Numeric.data x j = col a p x.index j := by
  obtain ⟨i,_,rfl⟩ := records_mem.mp h
  exact tabulate_read inside (g:=fun t => ⟨col a p i t,12⟩)

theorem inside (h : x ∈ (records a p n).out) : x.index < n := by
  obtain ⟨i,hi,rfl⟩ := records_mem.mp h
  exact hi

theorem reps_spec (a : Library) (p : Ports) (n : Nat) :
    let r := reps a p n
    Runs.Covers (col a p) p.size (List.range n) r.out ∧ r.work ≤ bill p.size n := by
  obtain ⟨⟨sub,cover,unique⟩,cost⟩ := Numeric.names_spec (records a p n).out p.size
  have recw (i : Nat) : (record a p i).work ≤ 2+15*p.size := by
    have := tabulate_work (n:=p.size) (g:=fun j => ⟨col a p i j,12⟩)
      (fun _ _ => Nat.le_refl 12)
    dsimp only [record]
    omega
  have rwk := tabulate_work (n:=n) (fun i _ => recw i)
  rw [records_len] at cost
  have repr : (reps a p n).out =
      ((Numeric.names (records a p n).out p.size).out.map Prod.fst).map Numeric.Row.index := by
    simp [reps]
  refine ⟨?_,?_⟩
  · rw [repr]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (inside (sub m))
    · intro i mi
      have h := records_mem.mpr ⟨i,List.mem_range.mp mi,rfl (a:=(record a p i).out)⟩
      obtain ⟨y,my,e⟩ := cover _ h
      refine ⟨y.index,List.mem_map.mpr ⟨y,my,rfl⟩,?_⟩
      intro j hj
      have f := e _ hj
      rw [data h j hj,data (sub my) j hj] at f
      exact f
    · rw [List.pairwise_map]
      apply unique.imp_of_mem
      intro x y mx my bad
      obtain ⟨j,jh,ne⟩ := bad
      rw [data (sub mx) _ jh,data (sub my) _ jh] at ne
      exact ⟨j,jh,ne⟩
  · dsimp only [reps,bill,records] at *
    simp only [Nat.add_mul] at rwk ⊢
    omega

def Good (a : Library) (p : Ports) :=
  0 < p.size ∧ ∀ j, j < p.size → key p j < a.size

end Diameter.Columns
