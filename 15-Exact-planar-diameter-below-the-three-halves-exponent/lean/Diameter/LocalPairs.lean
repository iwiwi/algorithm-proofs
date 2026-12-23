module

public import Diameter.Complement

@[expose] public section

/-!
# Small-block pair minima shared by all anchors
-/

namespace Diameter.Cuts

open Fan Meter Planar.QCircuit Envelope Names

variable {b n m R L h u k : Nat} {X U : Type} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {l : Sheets X n} {t : Sheets U n}

theorem at_id (d : Cuts b n) (j : Fin n) : point d.pos j.val = j :=
  Fin.ext (point_ok _ _ j.isLt)

structure Deck (X : Type) where
  names : X → Array Code
  pairs : Array Vectors

def vectors (d : Cuts b n) (l : Sheets X n) (t : Sheets U n) : Meter (Array Dictionary) :=
  tabulate n fun y =>
    let j := point d.pos y
    ⟨⟨d.len j, (l j).values,(t j).values⟩,6⟩

def codeList (d : Cuts b n) (l : Sheets X n) (x : X) :=
  tabulate n (fun y => (⟨(l (point d.pos y)).code x,4⟩ : Meter Code))

structure Ready (d : Cuts b n) (l : Sheets X n) (t : Sheets U n) (r : Deck X) : Prop where
  row : ∀ x j, (read (r.names x) j.val).out = (l j).code x
  built : r.pairs = (pairTables (vectors d l t).out).out

def prepare (I : Index X u) (d : Cuts b n) (l : Sheets X n) (t : Sheets U n) : Meter (Deck X) :=
  let q := Slots.store I (codeList d l)
  let a := vectors d l t
  let z := pairTables a.out
  ⟨⟨Slots.atKey I q.out,z.out⟩,q.work+a.work+z.work+3⟩

def deckCost (u n L R h : Nat) :=
  2+(1+7*n+4)*u+(1+9*n)+(1+(1+Dictionary.bill L R h+3)*n)+3

theorem dictAt (d : Cuts b n) (l : Sheets X n) (t : Sheets U n) (i : Fin n) :
    (read (vectors d l t).out i.val).out =
      ⟨d.len i,(l i).values,(t i).values⟩ := by
  rw [vectors,tabulate_read i.isLt,d.at_id]

theorem prepare_spec (I : Index X u) (left : Full d f L l) (right : Full d w R t)
    (width : ∀ i, d.len i ≤ h) :
    let z := prepare I d l t
    Ready d l t z.out ∧ z.work ≤ deckCost u n L R h := by
  have bnd : ∀ i, i < (vectors d l t).out.size →
      let a := (read (vectors d l t).out i).out
      0 < a.width ∧ a.localRows.size ≤ L ∧ a.columns.size ≤ R ∧ a.width ≤ h := by
    intro i hi
    rw [vectors,tabulate_size] at hi
    rw [dictAt d l t ⟨i,hi⟩]
    exact ⟨d.pos_len _,left.bound _,right.bound _,width _⟩
  have wc := pairTables_work bnd
  rw [vectors,tabulate_size] at wc
  constructor
  · refine ⟨?_,rfl⟩
    intro x j
    simp only [prepare,Slots.load,codeList,tabulate_read j.isLt,d.at_id]
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.add_le_add
    (Slots.cost I (fun x => tabulate_work (fun i _ => Nat.le_refl 4)))
    (tabulate_work (fun _ _ => Nat.le_refl 6))) wc

variable {r : Deck X} {c : Cuts b m} (a : Frame c d) (i : Fin m)

namespace Frame

def admissible (a : Frame c d) (i : Fin m) (t : Sheets U n) : Patterns where
  allowed u := ∃ j, a.parent j ≠ i ∧ u = piece c d i j
  count u := (t (point d.pos u.id)).count
  value u k j := (t (point d.pos u.id)).value k (j-u.lo)

theorem admissible_count (t : Sheets U n) (j : Fin n) :
    (a.admissible i t).count (piece c d i j) = (t j).count := by
  simp only [admissible,piece,d.at_id]

theorem column_value {B : Book} {v : X → Rope} (st : Stored B k v f)
    (x : X) (j : Nat) (h : j < c.rest i) :
    (v x).val 0 k (c.stop i+j) = f x (c.after i j) := by
  have e := c.place_after i h
  generalize c.after i j = y at *
  rcases e with e|e
  · rw [e,st.left]
  rw [e,st.right]

variable {a i}
theorem encoded {B : Book} {v : X → Rope} (st : Stored B k v f)
    (left : Full d f L l) (q : Ready d l t r) (x : X) {u : Block}
    (adm : (a.admissible i t).allowed u) :
    Coded (vectors d l t).out u (a.admissible i t) (read (r.names x) u.id).out
      (fun j => (v x).val 0 k (c.stop i+j)) := by
  obtain ⟨j,ne,rfl⟩ := adm
  obtain ⟨l₀,u₀,eq⟩ := a.interval ne
  have id : (piece c d i j).id = j.val := rfl
  constructor
  · rw [id,vectors,tabulate_size]; exact j.isLt
  · exact l₀
  · rw [id,dictAt];exact eq.symm
  · rw [id,dictAt,q.row];exact (left.ok j).mem _
  · rw [id,dictAt,admissible_count];rfl
  · intro y lo hi
    obtain ⟨h,e⟩ := a.column ne y lo hi
    rw [column_value i st x _ (Nat.lt_of_le_of_lt hi u₀),e,id,q.row,dictAt]
    exact (left.ok j).read x _ h
  · intro z _ y _ _
    simp only [admissible,id,d.at_id,dictAt,Sheet.value]

end Frame
end Diameter.Cuts
