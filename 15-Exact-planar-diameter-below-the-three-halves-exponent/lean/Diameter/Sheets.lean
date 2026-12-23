module

public import Diameter.TagSearch
public import Diameter.PairTable

@[expose] public section

/-!
# A numbered dictionary of normalized vectors

The cost of recovering a coordinate of a representative may differ
from the cost of a comparison or an initial scalar.
-/

namespace Diameter.Names

open Planar.QCircuit Envelope Meter

variable {X Z : Type} {f : X → Nat → Int} {p : Sort.Compare X}
  {n m d k e r q : Nat} {I : Index X n} {xs : List X} {z : X → Meter Z}

theorem lookup [Inhabited Z] {i : Nat} (hi : i < xs.length) :
    (read (array xs z).out i).out = (z xs[i]).out := by simp [Meter.read,array,hi]

def delta (f : X → Nat → Int) (x : X) (j : Nat) := f x j - f x 0

structure Input (X : Type) where
  cmp : Sort.Compare X
  get : X → Nat → Meter Int

structure Valid (a : Input X) (I : Index X n) (m : Nat) (f : X → Nat → Int)
    (d e : Nat) : Prop where
  cmp : Sort.Ordered a.cmp (Lex (delta f) m 0) I.list d
  get : ∀ x j, j < m → (a.get x j).out = f x j ∧ (a.get x j).work ≤ e

structure Sheet (X : Type) where
  code : X → Code
  values : Vectors
  deriving Inhabited

namespace Sheet

def count (s : Sheet X) := s.values.size

def value (s : Sheet X) := entry s.values

def rep (s : Sheet X) (i : Nat) (j : Nat) : Int := s.value i j

structure Right (s : Sheet X) (m : Nat) (f : X → Nat → Int) : Prop where
  mem : ∀ x, (s.code x).tag < s.count
  first : ∀ x, (s.code x).initial = f x 0
  eq : ∀ x j, j < m → s.value (s.code x).tag j = delta f x j
  use : ∀ i, i < s.count → ∃ x, ∀ j, j < m → s.value i j = delta f x j
  diff : ∀ i j, i < j → j < s.count → ∃ u, u < m ∧ s.value i u ≠ s.value j u

theorem Right.read {s : Sheet X} (h : s.Right m f) (x : X) (j : Nat) (p : j < m) :
    f x j = (s.code x).initial + s.value (s.code x).tag j := by
  rw [h.first,h.eq _ _ p,delta]
  omega

theorem Right.same {s : Sheet X} (h : s.Right m f) {x y : X} :
    (s.code x).tag = (s.code y).tag ↔ ∀ j, j < m → delta f x j = delta f y j := by
  constructor
  · intro e j u;rw [←h.eq _ _ u,←h.eq y _ u,e]
  intro eq
  have l (i j) (lt : (s.code i).tag < (s.code j).tag) :
      ∃ k, k < m ∧ delta f i k ≠ delta f j k := by
    obtain ⟨k,hk,d⟩ := h.diff _ _ lt (h.mem _)
    rw [h.eq _ _ hk,h.eq _ _ hk] at d
    exact ⟨_,hk,d⟩
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt;intro gt
    obtain ⟨j,hj,ne⟩ := l _ _ gt
    exact ne (eq _ hj).symm
  apply Nat.le_of_not_gt;intro lt
  obtain ⟨j,hj,ne⟩ := l _ _ lt
  exact ne (eq _ hj)

end Sheet

def coordinates (a : Input X) (m : Nat) (x : X) : Meter (Array Int) :=
  let s := a.get x 0
  let t := tabulate m fun j => let u := a.get x j; ⟨u.out-s.out,u.work+1⟩
  ⟨t.out,s.work+t.work+2⟩

def index (a : Input X) (t : Array X) (x : X) : Meter Code :=
  let j := tag a.cmp t x
  let q := a.get x 0
  ⟨⟨j.out,q.out⟩,j.work+q.work+1⟩

def pack (I : Index X n) (a : Input X) (m : Nat) : Meter (Sheet X) :=
  let z := Runs.name a.cmp I.list
  let reps := z.out.map Prod.fst
  let t := Slots.store I (index a reps.toArray)
  let y := array reps (coordinates a m)
  ⟨⟨Slots.atKey I t.out,y.out⟩,z.work+t.work+y.work+4*n+6⟩

def perRep (m e : Nat) := e+(1+(e+1+3)*m)+2

def fee (n m d e r k : Nat) :=
  Runs.bill d n+(2+(1+(d+2+1)*k+2+e+1+4)*n)+(1+(perRep m e+3)*r)+4*n+6

variable {a : Input X} (h : Valid a I m f d e) (ne : 0 < m)
include h ne

theorem coords (x : X) :
    (∀ j, j < m → (read (coordinates a m x).out j).out = delta f x j) ∧
    (coordinates a m x).work ≤ perRep m e := by
  have s := h.get x 0 ne
  constructor
  · intro j hj
    unfold coordinates
    dsimp only
    rw [tabulate_read hj]
    dsimp only [delta];rw [(h.get x j hj).1,s.1]
  exact Nat.add_le_add_right (Nat.add_le_add s.2
    (tabulate_work (g:=fun j => ⟨(a.get x j).out-(a.get x 0).out,(a.get x j).work+1⟩)
      (fun j l => Nat.add_le_add_right (h.get _ _ l).2 _))) _

def Counts (f : X → Nat → Int) (m r : Nat) :=
  ∀ xs : List X, xs.Pairwise (fun x y => ∃ i, i < m ∧ delta f x i ≠ delta f y i) →
    xs.length ≤ r

theorem spec (cap : n < 2^k) (lim : Counts f m r) :
    let z := pack I a m
    z.out.Right m f ∧ z.out.count ≤ r ∧ z.work ≤ fee n m d e r k := by
  let z := Runs.name a.cmp I.list
  let ys := z.out.map Prod.fst
  let s := (pack I a m).out
  obtain ⟨g,time⟩ := collect h.cmp
  have len : s.count = ys.length := by simp [Sheet.count,s,pack,array,ys,z]
  have count := lim ys (distinct g)
  have val (i : Nat) (hi : i < ys.length) (j : Nat) (hj : j < m) :
      s.value i j = delta f ys[i] j := by
    change (read (read (array ys (coordinates a m)).out i).out j).out = _
    rw [lookup hi]
    exact (coords h ne _).1 j hj
  have item (x : X) : s.code x = (index a ys.toArray x).out := Slots.load I _ _
  have idx (x : X) : (∃ u : (s.code x).tag < ys.length,
      ∀ j, j < m → delta f x j = delta f ys[(s.code x).tag] j) ∧
      (index a ys.toArray x).work ≤ 1+(d+2+1)*k+2+e+1 := by
    rw [item]
    have a := tag_spec g h.cmp cap x
    exact ⟨a.1,Nat.add_le_add_right (Nat.add_le_add a.2 (h.get _ _ ne).2) _⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,Nat.le_trans (Nat.le_of_eq len) count,?_⟩
  · intro x
    rw [len]
    exact (idx x).1.choose
  · intro x;rw [item];exact (h.get x _ ne).1
  · intro x j hj
    obtain ⟨hit,eq⟩ := (idx x).1
    exact (val _ hit _ hj).trans (eq _ hj).symm
  · intro i h;rw [len] at h;exact ⟨_,val i h⟩
  · intro i j lt top;rw [len] at top
    have hi := Nat.lt_trans lt top
    obtain ⟨u,hu,diff⟩ := List.pairwise_iff_getElem.mp (distinct g) i j hi top lt
    exact ⟨u,hu,by rw [val i hi u hu,val j top u hu];exact diff⟩
  have t := Slots.cost I (fun x => (idx x).2)
  have v := array_work (xs:=ys) (fun x _ => (coords h ne x).2)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add time t)
    (Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _))) _) _

end Diameter.Names
