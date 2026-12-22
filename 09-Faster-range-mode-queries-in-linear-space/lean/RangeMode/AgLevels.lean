module

public import RangeMode.AgSlices

@[expose] public section

namespace RangeMode.AG


open Tensor Thin Digits

def axis (ls : List Axis) (i : Nat) := ls.getD i (eye 1)

theorem getD_eq {α : Type} {L : List α} {i : Nat} (hi : i<L.length) (d : α) :
    L.getD i d = L[i] := by
  simp [List.getD,List.getElem?_eq_getElem hi]

theorem axis_mem {ls : List Axis} {i : Nat} (hi : i<ls.length) : axis ls i ∈ ls := by
  rw [axis,getD_eq hi]
  exact List.getElem_mem _

theorem axis_drop {ls : List Axis} {i : Nat} (hi : i<ls.length) :
    ls.drop i = axis ls i :: ls.drop (i+1) := by
  rw [axis,getD_eq hi]; exact List.drop_eq_getElem_cons hi

theorem axis_take {ls : List Axis} {i : Nat} (hi : i<ls.length) :
    ls.take (i+1) = ls.take i ++ [axis ls i] := by
  rw [List.take_add_one,List.getElem?_eq_getElem hi,axis,getD_eq hi]; rfl

theorem src_cat (a b : List Axis) : src (a++b) = src a*src b := by
  induction a with
  | nil => simp [src]
  | cons l a ih => simp [src,ih,Nat.mul_assoc]

theorem dst_cat (a b : List Axis) : dst (a++b) = dst a*dst b := by
  induction a with
  | nil => simp [dst]
  | cons l a ih => simp [dst,ih,Nat.mul_assoc]

variable {ls : List Axis} {i p V : Nat}

theorem good_drop (h : Good ls) (i : Nat) : Good (ls.drop i) :=
  fun l hl => h l (List.mem_of_mem_drop hl)

theorem good_take (h : Good ls) (i : Nat) : Good (ls.take i) :=
  fun l hl => h l (List.mem_of_mem_take hl)

theorem src_split (ls : List Axis) (i : Nat) :
    src (ls.take i) * src (ls.drop i) = src ls := by rw [←src_cat,List.take_append_drop]

theorem dst_split (ls : List Axis) (i : Nat) :
    dst (ls.take i) * dst (ls.drop i) = dst ls := by rw [←dst_cat,List.take_append_drop]

theorem src_drop (h : Good ls) (i : Nat) : src (ls.drop i) ≤ src ls :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (good_sizes (good_take h i)).1)
    (Nat.le_of_eq (src_split _ _))

theorem dst_drop (h : Good ls) (i : Nat) : dst (ls.drop i) ≤ dst ls :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (good_sizes (good_take h i)).2)
    (Nat.le_of_eq (dst_split _ _))

theorem src_take (h : Good ls) (i : Nat) : src (ls.take i) ≤ src ls :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (good_sizes (good_drop h i)).1)
    (Nat.le_of_eq (src_split _ _))

theorem src_step (hi : i<ls.length) :
    src (ls.take (i+1)) = src (ls.take i) * (axis ls i).src := by
  rw [axis_take hi,src_cat,src,src,Nat.mul_one]

def span (ls : List Axis) (i : Nat) := src (ls.take i) * dst (ls.drop i)

theorem span_bound (hn : Narrow p ls) (i : Nat) : span ls i ≤ src ls :=
  Nat.le_trans (Nat.mul_le_mul_left _
    (narrow_out (p:=p) (ls:=ls.drop i) (fun l hl => hn l (List.mem_of_mem_drop hl))))
    (Nat.le_of_eq (src_split _ _))

/-- Entries with the first i input coordinates followed by the output
coordinates for the suffix. Unused cells of a row are zero. -/
def level (ls : List Axis) (x : VectorI) (i : Nat) : VectorI := fun j =>
  let r := ls.drop i
  if j < span ls i then
    run (r.map Tensor.dense) (view x (j/dst r*src r)) (j%dst r)
  else 0

theorem level_pair (x : VectorI) {u z : Nat}
    (hu : u < src (ls.take i)) (hz : z < dst (ls.drop i)) :
    level ls x i (pair (dst (ls.drop i)) u z) =
      run ((ls.drop i).map Tensor.dense) (view x (u*src (ls.drop i))) z := by
  simp only [level,span,ite_eq_left (pair_lt hu hz),pair_fst hz,pair_snd hz]

theorem level_end (ls : List Axis) (x : VectorI) (j : Nat) :
    level ls x ls.length j = if j<src ls then x j else 0 := by
  simp [level,span,src,dst,run,view,Nat.mod_one]

theorem level_start (ls : List Axis) (x : VectorI) {j : Nat} (hj : j<dst ls) :
    level ls x 0 j = run (ls.map Tensor.dense) x j := by
  have viewzero : view x 0=x := by funext k; simp [view]
  simp [level,span,src,hj,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,viewzero]

def operand (ls : List Axis) (i j a : Nat) :=
  let w := dst (ls.drop i)
  let r := dst (ls.drop (i+1))
  pair r (pair (axis ls i).src (j/w) a) (j%w%r)

def outputDigit (ls : List Axis) (i j : Nat) :=
  j % dst (ls.drop i) / dst (ls.drop (i+1))

variable {j a : Nat}

theorem outside_lt (h : Good ls) (hi : i<ls.length)
    (hj : j<span ls i) (ha : a<(axis ls i).src) :
    pair (axis ls i).src (j/dst (ls.drop i)) a < src (ls.take (i+1)) := by
  rw [src_step hi]
  exact pair_lt ((Nat.div_lt_iff_lt_mul (good_sizes (good_drop h i)).2).mpr hj) ha

theorem operand_lt (h : Good ls) (hi : i<ls.length)
    (hj : j<span ls i) (ha : a<(axis ls i).src) :
    operand ls i j a<span ls (i+1) :=
  pair_lt (outside_lt h hi hj ha) (Nat.mod_lt _ (good_sizes (good_drop h (i+1))).2)

theorem output_lt (h : Good ls) (hi : i<ls.length) (j : Nat) :
    outputDigit ls i j < (axis ls i).dst := by
  apply (Nat.div_lt_iff_lt_mul (good_sizes (good_drop h (i+1))).2).mpr
  have he := Nat.mod_lt j (good_sizes (good_drop h i)).2
  rw [axis_drop hi,dst] at he ⊢ <;> assumption

theorem level_step (h : Good ls) (x : VectorI) (hi : i<ls.length) (hj : j<span ls i) :
    level ls x i j = dot (axis ls i).src (fun a => level ls x (i+1) (operand ls i j a))
      (coeff (axis ls i) (outputDigit ls i j)) := by
  let u := j/dst (ls.drop i)
  let z := j%dst (ls.drop i)
  let s := ls.drop (i+1)
  have step : level ls x i j =
      run ((axis ls i :: s).map Tensor.dense)
        (view x (u*src (axis ls i :: s))) z := by
    unfold level
    dsimp only
    rw [ite_eq_left hj]
    change run ((ls.drop i).map Tensor.dense) (view x (u*src (ls.drop i))) z = _
    rw [axis_drop hi]
  rw [step,List.map_cons,run,(dense_dims s).1,(dense_dims s).2,src]
  change dot _ (fun a => run (s.map Tensor.dense)
    (view (view x (u*((axis ls i).src*src s))) (a*src s)) (z%dst s)) _ = _
  apply sumI_congr
  intro a ha
  have hv : view (view x (u*((axis ls i).src*src s))) (a*src s) =
      view x (pair (axis ls i).src u a * src s) := by
    funext b
    simp only [view,pair,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  have hx := level_pair x (outside_lt h hi hj ha)
    (Nat.mod_lt z (good_sizes (good_drop h (i+1))).2)
  exact congrArg (fun y => y * coeff (axis ls i) (outputDigit ls i j) a)
    (by dsimp only; rw [hv]; exact hx.symm)

end RangeMode.AG
