module

public import Diameter.RawNames

@[expose] public section

/-!
# Subdividing named columns

Visit slices of representatives only. A later access follows one pointer
and adds the initial value of the containing block.
-/

namespace Diameter.Names

open Planar.QCircuit Envelope Meter

variable {X A : Type} {n m h k d e r p : Nat} {f : X → Nat → Int} {g : A → Nat → Int}

theorem Counts.reindex (a : Counts f m r) (present : ∀ i, ∃ x, ∀ j, j < m →
    delta g i j = delta f x j) : Counts g m r := by
  let v (i) := (present i).choose
  intro xs sep
  rw [←List.length_map (f:=v)]
  apply a
  rw [List.pairwise_map]
  apply sep.imp
  rintro i l ⟨j,b,ne⟩
  refine ⟨j,b,?_⟩
  simpa only [v,←(present i).choose_spec j b,←(present l).choose_spec j b] using ne

def transfer (id : X → Nat) (base : X → Int) (s : Sheet (Fin n)) : Sheet X :=
  ⟨fun x =>
    if b : id x < n then
      let z := s.code ⟨id x,b⟩
      ⟨z.tag,base x+z.initial⟩
    else default,s.values⟩

theorem transfer_spec {s : Sheet (Fin n)} {g : Fin n → Nat → Int} {id : X → Nat}
    {base : X → Int} (ok : s.Right m g) (pos : 0 < m)
    (hit : ∀ x, id x < n)
    (ref : ∀ x j, j < m → g ⟨id x,hit x⟩ j = f x j - base x)
    (copies : ∀ z, ∃ x, ∀ j, j < m → delta g z j = delta f x j) :
    (transfer id base s).Right m f := by
  have tag (x) : ((transfer id base s).code x).tag = (s.code ⟨id x,hit x⟩).tag := by
    simp only [transfer,dite_eq_left (hit x)]
  constructor
  · intro x;rw [tag];exact ok.mem _
  · intro x
    simp only [transfer,dite_eq_left (hit x),ok.first,ref x 0 pos]
    omega
  · intro x j hj
    rw [tag]
    exact (ok.eq _ _ hj).trans (by rw [delta,ref x j hj,ref x 0 pos,delta];omega)
  · intro i b
    obtain ⟨z,gz⟩ := ok.use i b
    obtain ⟨x,fx⟩ := copies z
    exact ⟨x,fun j hj => (gz j hj).trans (fx j hj)⟩
  exact ok.diff

theorem fee_more (a : n ≤ p) (b : m ≤ h) :
    fee n m d e r k ≤ fee p h d e r k := by
  have u := Nat.mul_le_mul_left (d+7) (depth_mono a)
  have v : Runs.bill d n ≤ Runs.bill d p :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left u _) _) _) a) _
  have z : perRep m e ≤ perRep h e := Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _) _) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add v
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right z _)) _))
    (Nat.mul_le_mul_left _ a)) _

end Diameter.Names

namespace Diameter.Cuts.Frame

open Names Planar.QCircuit Meter

variable {U : Type} {b m n L R h k : Nat} {c : Cuts b m} {d : Cuts b n}
  (a : Frame c d) (q : Sheets U m) (j : Fin n)

abbrev Labels := Fin (q (a.parent j)).count

def partRow (z : a.Labels q j) (i : Nat) : Int :=
  (q (a.parent j)).value z.val (c.offset (a.parent j) (d.col j i))

def subdivide : Meter (Sheet U) :=
  let u := pack (Index.fin (q (a.parent j)).count)
    (plain (fun z i => ⟨a.partRow q j z i,10⟩) (d.len j)) (d.len j)
  let r := (q (a.parent j)).code
  ⟨transfer (fun x => (r x).tag) (fun x => (r x).initial) u.out,u.work+5⟩

def refineAll : Meter (Sheets U n) :=
  let z := Slots.store (Index.fin n) (a.subdivide q)
  ⟨Slots.atKey (Index.fin n) z.out,z.work+2⟩

def divideCost (R h L n k : Nat) := 2+(Names.fee R h (plainCost h 10) 10 L k+5+4)*n+2

variable {q} {w : U → Fin b → Int} (names : Full c w R q)
include names

theorem partRows (z : a.Labels q j) :
    ∃ x, ∀ i, i < d.len j → delta (a.partRow q j) z i = delta (row d w j) x i := by
  obtain ⟨x,dx⟩ := (names.ok (a.parent j)).use z.val z.isLt
  have eq (i) : a.partRow q j z i = w x (d.col j i)-w x (c.lo (a.parent j)) := by
    have mem := a.parent_mem j (d.col_mem j i)
    rw [partRow,dx _ (c.offset_lt mem),delta,row,row,c.col_at mem,c.col_first]
  exact ⟨x,fun i _ => by rw [delta,eq,eq,delta,row,row];omega⟩

theorem subdivide_spec (room : R < 2^k) (width : d.len j ≤ h)
    (lim : Counts (row d w j) (d.len j) L) :
    let z := a.subdivide q j
    z.out.Right (d.len j) (row d w j) ∧ z.out.count ≤ L ∧
    z.work ≤ Names.fee R h (plainCost h 10) 10 L k+5 := by
  let f (z i) := (⟨a.partRow q j z i,10⟩ : Meter Int)
  have ops := plain_spec (r:=f) (f:=a.partRow q j)
    (fun _ _ _ => ⟨rfl,Nat.le_refl 10⟩) (d.pos_len j) (Index.fin _) width
  have bounds := names.bound (a.parent j)
  obtain ⟨ok,t,g⟩ := spec ops (d.pos_len j) (Nat.lt_of_le_of_lt bounds room)
    (lim.reindex (a.partRows j names))
  refine ⟨transfer_spec ok (d.pos_len j) (names.ok (a.parent j)).mem ?_
    (a.partRows j names),t,Nat.add_le_add_right (Nat.le_trans g (fee_more bounds width)) _⟩
  intro x i _
  exact (names.val (a.parent j) _ (a.parent_mem j (d.col_mem j i)) x).trans
    (by rw [names.first];rfl)

theorem refine_spec (room : R < 2^k) (width : ∀ j, d.len j ≤ h)
    (lim : ∀ j, Counts (row d w j) (d.len j) L) :
    let z := a.refineAll q
    Full d w L z.out ∧ z.work ≤ divideCost R h L n k := by
  have t := fun j => a.subdivide_spec j names room (width j) (lim j)
  refine ⟨⟨?_,?_⟩,Nat.add_le_add_right (Slots.cost _ (fun i => (t i).2.2)) _⟩
  · intro i;rw [refineAll];dsimp only;rw [Slots.load];exact (t i).1
  intro i;rw [refineAll];dsimp only;rw [Slots.load];exact (t i).2.1

end Diameter.Cuts.Frame
