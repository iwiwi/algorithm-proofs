module

public import Diameter.Short.Insert
public import Diameter.RawNames

@[expose] public section

/-!
# Creating a sheet after all insertions
-/

namespace Diameter.Short

open Planar.QCircuit Envelope Meter Names

variable {X C : Type} {n m d e u k r : Nat}
  {f : X → Nat → Int} {a : Indexing X C} {xs : List (X × C)} {x : X}

def codeAt (a : Indexing X C) (xs : List (X × C)) (x : X) : Meter Code :=
  let j := seek a xs x
  let q := a.get x 0
  ⟨⟨j.out-1,q.out⟩,j.work+q.work+3⟩

def sheet (I : Index X n) (a : Indexing X C) (m : Nat) : Meter (Sheet X) :=
  let z := scan a I.list
  let t := Slots.store I (codeAt a z.out)
  let y := array (z.out.map Prod.fst) (coordinates (plain a.get m) m)
  ⟨⟨Slots.atKey I t.out,y.out⟩,z.work+t.work+y.work+4*z.out.length+n+6⟩

def sheetFee (n m d e u r k : Nat) :=
  (1+n*visitFee d k+r*(u+4))+(2+(query d k+e+3+4)*n)+(1+(perRep m e+3)*r)+4*r+n+6

theorem spec {I : Index X n} (v : Valid a f m d e u) (ne : 0 < m)
    (cap : n < 2^k) (lim : Counts f m r) :
    let z := sheet I a m
    z.out.Right m f ∧ z.out.count ≤ r ∧ z.work ≤ sheetFee n m d e u r k := by
  let z := scan a I.list
  let ys := z.out.map Prod.fst
  let s := (sheet I a m).out
  have bound : I.list.length < 2^k := by rw [I.length];exact cap
  obtain ⟨o,g,time,fit⟩ := scan_spec v bound
  rw [I.length] at time fit
  have len : s.count = ys.length := by simp [Sheet.count,s,sheet,array,ys,z]
  have align : ys.length = z.out.length := List.length_map _
  have count := lim ys (separate o)
  have short : z.out.length ≤ r := align ▸ count
  have valid := plain_spec v.get ne I (Nat.le_refl m)
  have val (i : Nat) (hi : i < ys.length) (j : Nat) (hj : j < m) :
      s.value i j = delta f ys[i] j := by
    change (read (read (array ys (coordinates (plain a.get m) m)).out i).out j).out = _
    rw [lookup hi]
    exact (coords valid ne _).1 j hj
  have item (x : X) : s.code x = (codeAt a z.out x).out := Slots.load I _ _
  have idx (x : X) : (∃ h : (s.code x).tag < ys.length,
      ∀ j, j < m → delta f x j = delta f ys[(s.code x).tag] j) ∧
      (codeAt a z.out x).work ≤ query d k+e+3 := by
    rw [item]
    obtain ⟨⟨b,h⟩,w⟩ := hit v o (Nat.lt_of_le_of_lt fit cap) x (g x (I.all _))
    refine ⟨⟨by rw [align];exact b,fun j hj => ?_⟩,
      Nat.add_le_add_right (Nat.add_le_add w (v.get _ _ ne).2) _⟩
    rw [List.getElem_map]
    exact h j hj
  refine ⟨⟨?_,?_,?_,?_,?_⟩,Nat.le_trans (Nat.le_of_eq len) count,?_⟩
  · intro x;rw [len];exact (idx x).1.choose
  · intro x;rw [item];exact (v.get x _ ne).1
  · intro x j hj
    obtain ⟨found,eq⟩ := (idx x).1
    exact (val _ found _ hj).trans (eq _ hj).symm
  · intro i h;rw [len] at h;exact ⟨_,val i h⟩
  · intro i j lt top;rw [len] at top
    have hi := Nat.lt_trans lt top
    obtain ⟨u,hu,diff⟩ := List.pairwise_iff_getElem.mp (separate o) i j hi top lt
    exact ⟨u,hu,by rw [val i hi u hu,val j top u hu];exact diff⟩
  have t := Slots.cost I (fun x => (idx x).2)
  have w := array_work (xs:=ys) (fun x _ => (coords valid ne x).2)
  have bill := Nat.le_trans time (Nat.add_le_add_left (Nat.mul_le_mul_right (u+4) short) _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bill t)
    (Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)))
      (Nat.mul_le_mul_left _ short)) _) _

end Diameter.Short
