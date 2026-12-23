module

public import Diameter.SwitchTable

@[expose] public section

/-!
# Pair tables of normalized vectors

A dictionary entry is an explicit finite integer array. A pair table is
shared by all nodes using the same small interval. The two initial values
are omitted from the table and restored by the query.
-/

namespace Diameter.Envelope

open Meter

abbrev Vectors := Array (Array Int)

def entry (a : Vectors) (i j : Nat) : Int := (read (read a i).out j).out

/-- One interval's dictionaries. localRows is indexed by normalized row
name and columns by normalized query name. -/
structure Dictionary where
  width : Nat
  localRows : Vectors
  columns : Vectors
  deriving Inhabited

namespace Dictionary

variable {a : Dictionary} {i k j l r h d : Nat}

/-- Score on an actual position. Two array reads per vector. -/
def cell (a : Dictionary) (i k j : Nat) : Meter Int :=
  ⟨entry a.localRows i j + entry a.columns k j,5⟩

def one (a : Dictionary) (i k : Nat) :=
  (lowest (cell a i k) (List.range a.width)).add (1+a.width)

def build (a : Dictionary) : Meter Vectors :=
  tabulate a.localRows.size (fun i => tabulate a.columns.size (one a i))

def bill (l r h : Nat) := 1+(1+(2+h+7*h+3)*r+3)*l

theorem one_work (a : Dictionary) (pos : 0 < a.width) (i k : Nat) :
    (one a i k).work ≤ 2+a.width+7*a.width := by
  have z := lowest_work (xs:=List.range a.width) (g:=cell a i k) (d:=5)
    (by simp [Nat.ne_of_gt pos]) (fun _ _ => Nat.le_refl _)
  rw [List.length_range] at z
  change _ ≤ 1+7*a.width at z
  simp only [one,Meter.add_work]
  omega

theorem build_work (a : Dictionary) (pos : 0 < a.width) :
    a.build.work ≤ bill a.localRows.size a.columns.size a.width :=
  tabulate_work (fun i _ => tabulate_work (fun k _ => a.one_work pos i k))

theorem bill_mono (wl : a.localRows.size ≤ l) (wr : a.columns.size ≤ r) (wh : a.width ≤ h) :
    bill a.localRows.size a.columns.size a.width ≤ bill l r h := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul _ wl
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by omega) wr

theorem minimum (pos : 0 < a.width) (ih : i < a.localRows.size)
    (kh : k < a.columns.size) (v : Int) :
    v ≤ entry a.build.out i k ↔
      ∀ j, j < a.width → v ≤ entry a.localRows i j + entry a.columns k j := by
  unfold entry build
  rw [tabulate_read ih,tabulate_read kh]
  simp only [one,Meter.add_out,lowest_spec _ _ (by simp [Nat.ne_of_gt pos] :
    List.range a.width ≠ []),List.mem_range,cell,entry]

end Dictionary

/-- Use the name and constant of a row, with the normalizing value
already subtracted from the constant. -/
structure Code where
  tag : Nat
  initial : Int
  deriving Inhabited, Repr

def pairRead (tables : Array Vectors) (c : Code) (b : Block) (k : Nat) : Meter Int :=
  ⟨c.initial + entry (read tables b.id).out c.tag k,4⟩

def pairTables (dict : Array Dictionary) :=
  tabulate dict.size (fun i => (read dict i).out.build.add 1)

theorem pairTables_work {dict : Array Dictionary} {l r h : Nat}
    (bounds : ∀ i, i < dict.size →
      let a := (read dict i).out
      0 < a.width ∧ a.localRows.size ≤ l ∧ a.columns.size ≤ r ∧ a.width ≤ h) :
    (pairTables dict).work ≤ 1+(1 + Dictionary.bill l r h + 3)*dict.size := by
  apply tabulate_work
  intro i hi
  obtain ⟨pos,wl,wr,wh⟩ := bounds i hi
  exact Nat.add_le_add_left (Nat.le_trans (Dictionary.build_work _ pos)
    (Dictionary.bill_mono wl wr wh)) _

/-- Codes must encode the true shifted row on each covered position.
Allowed blocks have a positive width matching the stored dictionary. -/
structure Coded (dict : Array Dictionary) (b : Block) (p : Patterns)
    (c : Code) (f : Nat → Int) : Prop where
  present : b.id < dict.size
  width : b.lo ≤ b.hi
  arity : (read dict b.id).out.width = b.hi+1-b.lo
  row : c.tag < (read dict b.id).out.localRows.size
  col : p.count b = (read dict b.id).out.columns.size
  values : ∀ j, b.lo ≤ j → j ≤ b.hi →
    f j = c.initial + entry (read dict b.id).out.localRows c.tag (j-b.lo)
  weights : ∀ k, k < p.count b → ∀ j, b.lo ≤ j → j ≤ b.hi →
    p.value b k j = entry (read dict b.id).out.columns k (j-b.lo)

theorem pairRead_spec {X : Type} {dict : Array Dictionary} {c : Code}
    {p : Patterns} {f : X → Nat → Int} {x : X} {q : Question}
    (v : p.valid q) (enc : Coded dict q.block p c (f x)) :
    q.bound ≤ (pairRead (pairTables dict).out c q.block q.name).out ↔ p.pass f q x := by
  let a := (read dict q.block.id).out
  have len : a.width = q.block.hi+1-q.block.lo := enc.arity
  have order := enc.width
  have nk : q.name < a.columns.size := by
    have := v.2
    rwa [enc.col] at this
  have w := Dictionary.minimum (a:=a) (by omega) enc.row nk (q.bound-c.initial)
  simp only [pairRead,pairTables,tabulate_read enc.present,Meter.add_out]
  change q.bound ≤ c.initial + entry a.build.out c.tag q.name ↔ _
  constructor
  · intro bound j lo hi
    have p1 := w.mp (by omega) (j-q.block.lo) (by omega)
    rw [enc.values _ lo hi,enc.weights _ v.2 _ lo hi]
    unfold a at p1
    omega
  · intro ok
    have claim : q.bound-c.initial ≤ entry a.build.out c.tag q.name := by
      apply w.mpr
      intro j hj
      have eq : q.block.lo+j-q.block.lo = j := by omega
      have lb : q.block.lo ≤ q.block.lo+j := by omega
      have ub : q.block.lo+j ≤ q.block.hi := by omega
      have z := ok (q.block.lo+j) lb ub
      rw [enc.values _ lb ub,enc.weights _ v.2 _ lb ub,eq] at z
      unfold a
      omega
    omega

/-- One code lookup and one shared pair-table lookup. -/
def pairScore {X : Type} (tables : Array Vectors) (code : X → Block → Meter Code)
    (x : X) (b : Block) (k : Nat) :=
  (code x b).next (fun c => pairRead tables c b k)

theorem pairScore_spec {X : Type} {dict : Array Dictionary} {code : X → Block → Meter Code}
    {p : Patterns} {f : X → Nat → Int} {x : X} {q : Question} {d : Nat}
    (v : p.valid q) (enc : Coded dict q.block p (code x q.block).out (f x))
    (fee : (code x q.block).work ≤ d) :
    let a := pairScore (pairTables dict).out code x q.block q.name
    (q.bound ≤ a.out ↔ p.pass f q x) ∧ a.work ≤ d+5 := by
  exact ⟨pairRead_spec v enc,show (code x q.block).work + 1 + 4 ≤ d+5 by omega⟩

end Diameter.Envelope
