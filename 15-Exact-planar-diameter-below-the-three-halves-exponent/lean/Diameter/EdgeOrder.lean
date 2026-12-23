module

public import Diameter.EmitTests

@[expose] public section

/-!
# The cyclic order of tests at an anchor
-/

namespace Diameter.Cuts.Frame

open Meter Planar.QCircuit Planar.Credit Envelope Names

variable {b m n T R : Nat} {c : Cuts b m} {d : Cuts b n}
  {es : Pairs} {a : Frame c d} {h : Fin m → List (Item m n)}
  {U : Type} {t : Sheets U n} {w : U → Fin b → Int}

def key (c : Cuts b m) (d : Cuts b n) (i : Fin m) (x : Item m n) :=
  (piece c d i x.2).lo

def ordered (c : Cuts b m) (d : Cuts b n) (i : Fin m) (zs : List (Item m n)) :=
  Sort.unique (key c d i) zs

structure Sorted (a : Frame c d) (es : Pairs) (i : Fin m) (zs : List (Item m n)) : Prop where
  mem : ∀ j : Fin n, (i,j) ∈ zs ↔ a.parent j ≠ i ∧ Adj es i.val (a.parent j).val
  head : ∀ e ∈ zs, e.1 = i
  ord : zs.Pairwise fun e f => (piece c d i e.2).hi < (piece c d i f.2).lo

theorem order_spec (ok : Neighbors a es h T) (i : Fin m) :
    let z := ordered c d i (h i)
    Sorted a es i z.out ∧ z.out.length ≤ (h i).length ∧
      z.work ≤ 5+Sort.rate (h i).length*(h i).length := by
  have inj (x) (mx : x ∈ h i) (y) (my : y ∈ h i) (e : key c d i x = key c d i y) :
      x = y := by
    obtain ⟨l,u,_⟩ := (ok.mem ..).mp mx
    obtain ⟨r,v,_⟩ := (ok.mem ..).mp my
    apply Prod.ext (l.trans r.symm)
    apply Classical.byContradiction
    intro ne
    have := a.separated u v ne
    have := (a.interval u).1
    have := (a.interval v).1
    unfold key at e
    omega
  obtain ⟨mem,o,len,work⟩ := Sort.unique_spec _ _ inj
  refine ⟨⟨?_,fun e m => ((ok.mem ..).mp ((mem e).mp m)).1,?_⟩,len,work⟩
  · intro j
    rw [ordered,mem,ok.mem,and_iff_right rfl]
  apply o.imp_of_mem
  intro x y mx my lt
  have u := ((ok.mem ..).mp ((mem x).mp mx)).2.1
  have v := ((ok.mem ..).mp ((mem y).mp my)).2.1
  have ne : x.2 ≠ y.2 := fun eq => Nat.ne_of_lt lt (congrArg (fun j => (piece c d i j).lo) eq)
  have := (a.interval v).1
  unfold key at lt
  exact (a.separated u v ne).resolve_right (by omega)

def query (a : Frame c d) (i : Fin m) (t : Sheets U n) (u : U) (j : Fin n) : Question :=
  let z := (t j).code u
  ⟨piece c d i j,z.tag,penalty i.val (a.parent j).val - z.initial⟩

def list (a : Frame c d) (i : Fin m) (t : Sheets U n) (u : U) (zs : List (Item m n)) :=
  zs.map fun x => a.query i t u x.2

variable {i : Fin m} {zs : List (Item m n)}

theorem Sorted.info (q : Sorted a es i zs) (x : Item m n) (hx : x ∈ zs) :
    a.parent x.2 ≠ i ∧ Adj es i.val (a.parent x.2).val :=
  (q.mem x.2).mp (by rw [←q.head x hx];exact hx)

theorem Sorted.seq (q : Sorted a es i zs) (t : Sheets U n) (u : U) :
    (a.list i t u zs).Pairwise Trial.precedes := by
  rw [list,List.pairwise_map]
  exact q.ord

theorem Sorted.valid (q : Sorted a es i zs) (u : U) (full : Full d w R t) :
    ∀ v ∈ a.list i t u zs, (a.admissible i t).valid v := by
  intro v m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  refine ⟨⟨_,(q.info _ hx).1,rfl⟩,?_⟩
  change ((t x.2).code u).tag < (a.admissible i t).count (piece c d i x.2)
  rw [admissible_count]
  exact (full.ok _).mem _

end Diameter.Cuts.Frame
