module

public import Diameter.PortMatrix
public import Diameter.RawNames
public import Diameter.PlanarImage

@[expose] public section

/-!
# A library shared by the tiny pieces

There is one explicit vector per distinct terminal, independently of
the number of incidences. Only its number and first value are needed
for building an implicit row in a tiny piece.
-/

namespace Diameter.Names

variable {V U : Type} {n B : Nat} {f : V → Nat → Int}

theorem Counts.restrict (q : Counts f n B) (u : U → V) : Counts (fun x => f (u x)) n B := by
  intro xs p
  rw [← List.length_map (f:=u)]
  apply q
  exact List.pairwise_map.mpr p

end Diameter.Names

namespace Diameter.Tiny

open Meter Planar.QCircuit Names Columns

structure Library (V : Type) where
  rows : RowTable.Library
  atPort : V → Port

variable {V : Type} {xs : List (Data V)} {z t k n B U v : Nat}
  {δ : V → V → Int} {b : Labels V} {prices : V → Nat → Int} {a : Library V}

structure Stored (xs : List (Data V)) (a : Library V) (n B U : Nat)
    (prices : V → Nat → Int) : Prop where
  number : a.rows.size ≤ B
  bound : ∀ i, i < a.rows.size → ∀ j, j < n → (RowTable.val a.rows i j).natAbs ≤ U
  use : ∀ i, i < a.rows.size → ∃ x, ∀ j, j < n → RowTable.val a.rows i j = delta prices x j
  diff : ∀ i l, i < l → l < a.rows.size → ∃ j, j < n ∧
    RowTable.val a.rows i j ≠ RowTable.val a.rows l j
  range : ∀ x, terminal xs x → (a.atPort x).key < a.rows.size
  start : ∀ x, terminal xs x → RowTable.val a.rows (a.atPort x).key 0 = 0
  hit : ∀ x, terminal xs x → ∀ j, j < n →
    RowTable.val a.rows (a.atPort x).key j + (a.atPort x).first = prices x j

def input (b : Labels V) (α : V → Nat → Int) (n : Nat) :=
  plain (fun (i : Fin b.n) j => ⟨α (b.rep i.val) j,12⟩) n

def library (b : Labels V) (α : V → Nat → Int) (n : Nat) : Meter (Library V) :=
  let s := Names.pack (Index.fin b.n) (input b α n) n
  ⟨⟨s.out.values,fun x =>
     if p : b.no x < b.n then
       let code := s.out.code ⟨b.no x,p⟩
       ⟨code.tag,code.initial⟩
     else default⟩,s.work+2⟩

def libraryPrice (N n B k : Nat) := fee N n (plainCost n 12) 12 B k + 2

theorem library_spec (rank : Ranked xs b) (room : b.n < 2^k) (ne : 0 < n)
    (lim : Counts prices n B) (width : ∀ x j, j < n → (delta prices x j).natAbs ≤ U)
    {α : V → Nat → Int} (exact : ∀ x, terminal xs x → ∀ j, j < n → α x j = prices x j) :
    let r := library b α n
    Stored xs r.out n B U prices ∧ r.work ≤ libraryPrice b.n n B k := by
  let f := fun (i : Fin b.n) => prices (b.rep i.val)
  have q : Valid (input b α n) (Index.fin b.n) n f (plainCost n 12) 12 := by
    apply plain_spec _ ne _ (Nat.le_refl _)
    intro x j h
    exact ⟨exact _ (rank.right _ x.isLt).1 _ h,Nat.le_refl _⟩
  let s := (Names.pack (Index.fin b.n) (input b α n) n).out
  obtain ⟨g,size,c⟩ := spec q ne room (lim.restrict (fun (i : Fin b.n) => b.rep i.val))
  have atP (x : V) (m : terminal xs x) :
      (library b α n).out.atPort x =
        ⟨(s.code ⟨b.no x,rank.range _ m⟩).tag,(s.code ⟨b.no x,rank.range _ m⟩).initial⟩ := by
    simp only [library,dite_eq_left (rank.range _ m),s]
  refine ⟨⟨size,?_,?_,g.diff,?_,?_,?_⟩,Nat.add_le_add_right c _⟩
  · intro i h j hj
    obtain ⟨x,d⟩ := g.use _ h
    change (s.value i j).natAbs ≤ _
    rw [d _ hj]
    exact width _ _ hj
  · intro i hi
    obtain ⟨x,e⟩ := g.use _ hi
    exact ⟨b.rep x.val,e⟩
  · intro x m
    rw [atP x m]
    exact g.mem _
  · intro x m
    rw [atP x m]
    change s.value (s.code ⟨b.no x,rank.range _ m⟩).tag 0 = 0
    rw [g.eq _ _ ne,delta,Int.sub_self]
  intro x m j hj
  rw [atP x m]
  change s.value (s.code ⟨b.no x,rank.range _ m⟩).tag j + (s.code ⟨b.no x,rank.range _ m⟩).initial = _
  rw [Int.add_comm,← g.read _ _ hj]
  dsimp only [f]
  rw [rank.left x m]

end Diameter.Tiny
