module

public import Diameter.Divide.Exact

@[expose] public section

/-!
# Enumerating unequal chains in linear work
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}

def row (m : D → Nat) (d : D) : Meter (List (Cell m)) :=
  ⟨List.ofFn (fun i : Fin (m d) => ⟨(d,i.val),i.isLt⟩),m d+1⟩

theorem row_size (m : D → Nat) (d : D) : (row m d).out.length = m d := List.length_ofFn

theorem row_unique (m : D → Nat) (d : D) : (row m d).out.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j l r p e
  simp only [row,List.getElem_ofFn] at e
  exact Nat.ne_of_lt p (congrArg (fun x : Cell m => x.val.2) e)

theorem all_unique (m : D → Nat) {xs : List D} (a : xs.Nodup) :
    (Wide.gather xs (row m)).out.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons d xs ih =>
    obtain ⟨l,r⟩ := List.nodup_cons.mp a
    refine List.nodup_append.mpr ⟨row_unique ..,ih r,?_⟩
    rintro x p y q rfl
    obtain ⟨e,u,t⟩ := Wide.gathered.mp q
    have c (i) (h : x ∈ (row m i).out) : x.val.1 = i := by
      obtain ⟨_,rfl⟩ := List.mem_ofFn.mp h
      rfl
    exact l (((c e t).symm.trans (c d p)) ▸ u)

def value (I : Index D h) (m : D → Nat) (i : Nat) :=
  if b : i < h then m (I.val ⟨i,b⟩) else 0

def offsets (I : Index D h) (m : D → Nat) :=
  (Buckets.scan (value I m) h 0 0).toArray

def rank (I : Index D h) (a : Array Nat) (x : Cell m) :=
  (Meter.read a (I.key x.val.1).val).out + x.val.2

theorem offset_spec (I : Index D h) (m : D → Nat) (le : i ≤ h) :
    (Meter.read (offsets I m) i).out =
      ((I.list.take i).flatMap (fun d => (row m d).out)).length := by
  change ((Buckets.scan (value I m) h 0 0).toArray[i]?).getD 0 = _
  rw [List.getElem?_toArray]
  have b := Buckets.read_scan (value I m) h 0 i le
  rw [Nat.zero_add,Buckets.sums] at b
  rw [b,Option.getD_some]
  clear b
  induction i with
  | zero => simp [Buckets.sums]
  | succ j ih =>
    have c : j < h := le
    have f : j < I.list.length := by rw [I.length]; exact c
    rw [Buckets.sums,ih (Nat.le_of_lt c),List.take_succ_eq_append_getElem f,
      List.flatMap_append,List.length_append]
    simp [row_size,value,c,Index.list]

theorem selected (I : Index D h) (x : Cell m) :
    (Wide.gather I.list (row m)).out[rank I (offsets I m) x]? = some x := by
  let i := (I.key x.val.1).val
  have l : i < h := (I.key x.val.1).isLt
  have r : i < I.list.length := by rw [I.length];exact l
  let f := fun d => (row m d).out
  have identify : I.list[i] = x.val.1 := by
    simp only [Index.list,List.getElem_ofFn,i,I.left]
  have split : I.list = I.list.take i ++ x.val.1 :: I.list.drop (i+1) := by
    have u := List.take_append_drop i I.list
    rw [List.drop_eq_getElem_cons r,identify] at u
    exact u.symm
  have b : x.val.2 < (f x.val.1).length := by simp only [f,row_size];exact x.property
  change (I.list.flatMap f)[(Meter.read (offsets I m) i).out+x.val.2]? = _
  rw [offset_spec I m (Nat.le_of_lt l)]
  conv => lhs; arg 1; rw [split]
  rw [List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem?_append_left b]
  simp only [f,row,List.getElem?_ofFn,dite_eq_left x.property]

theorem numbered (I : Index D h) (m : D → Nat) :
    let a := offsets I m
    let l := (Wide.gather I.list (row m)).out
    (∀ x : Cell m, rank I a x < l.length) ∧
      ∀ i : Fin l.length, rank I a l[i] = i.val := by
  let l := (Wide.gather I.list (row m)).out
  have nd := List.pairwise_iff_getElem.mp
    (List.nodup_iff_pairwise_ne.mp (all_unique m I.unique))
  constructor
  · intro x
    exact (List.getElem?_eq_some_iff.mp (selected I x)).choose
  intro i
  obtain ⟨hi,v⟩ := List.getElem?_eq_some_iff.mp (selected I l[i])
  rcases Nat.lt_trichotomy (rank I (offsets I m) l[i]) i.val with a|a|a
  · exact (nd _ _ hi i.isLt a v).elim
  · exact a
  exact (nd _ _ i.isLt hi a v.symm).elim

def enumerate (I : Index D h) (m : D → Nat) : Meter (Enumeration (Cell m)) :=
  let a := offsets I m
  let t := Wide.gather I.list (row m)
  let key (x : Cell m) : Fin t.out.length := ⟨rank I a x,(numbered I m).1 x⟩
  let val (i : Fin t.out.length) := t.out[i]
  have left (x) : val (key x) = x :=
    (List.getElem?_eq_some_iff.mp (selected I x)).choose_spec
  have right (i) : key (val i) = i := Fin.ext ((numbered I m).2 i)
  ⟨⟨t.out.length,⟨key,val,left,right⟩⟩,t.work+8*h+5⟩

theorem enumerate_spec (I : Index D h) (m : D → Nat) :
    let t := enumerate I m
    t.out.n = sumOf m I.list ∧ t.work ≤ 12*h+2*sumOf m I.list+6 := by
  have a : (Wide.gather I.list (row m)).out.length = sumOf m I.list := by
    rw [Wide.length];simp only [row_size]
  refine ⟨a,?_⟩
  change (Wide.gather I.list (row m)).work+8*h+5 ≤ _
  have fee (xs : List D) : (Wide.gather xs (row m)).work = 1+4*xs.length+2*sumOf m xs := by
    change 1+sumOf (fun d => 3+(row m d).work+(row m d).out.length) xs = _
    simp only [row_size]
    induction xs <;> simp [row] at * <;> omega
  rw [fee,I.length]
  omega

end Diameter.Divide
