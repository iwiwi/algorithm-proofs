module

public import Diameter.HeavySteps

@[expose] public section

namespace Diameter.Names.Sheet

variable {X : Type} {m : Nat} {s : Sheet X} {f : X → Nat → Int}

theorem Right.repTag (q : s.Right m f) {t : Nat} (ht : t < s.count) :
    ∃ x, (s.code x).tag = t := by
  obtain ⟨x,u⟩ := q.use t ht
  refine ⟨x,?_⟩
  rcases Nat.lt_trichotomy (s.code x).tag t with a|e|a
  · obtain ⟨j,h,no⟩ := q.diff _ _ a ht
    exact (no ((q.eq _ _ h).trans (u _ h).symm)).elim
  · exact e
  obtain ⟨j,h,no⟩ := q.diff _ _ a (q.mem _)
  exact (no ((u _ h).trans (q.eq _ _ h).symm)).elim

end Diameter.Names.Sheet

namespace Diameter.Cuts

open Names

variable {X : Type} {b m : Nat} {c : Cuts b m} {f : X → Fin b → Int}
  {s : Sheet X} {i : Fin m}

def absolute (c : Cuts b m) (i : Fin m) : Segment :=
  ⟨(c.lo i).val,(c.hi i).val,by have := c.range i;have := c.last i;omega⟩

theorem to_abs {j : Nat} (h : j < c.len i) :
    (c.absolute i).In ((c.lo i).val+j) := by
  have := c.last i
  unfold len at h
  simp only [absolute,Segment.In];omega

theorem in_abs (j : Nat) (h : j < c.len i) (x : X) :
    lifted f x ((c.lo i).val+j) = row c f i x j := by
  rw [←c.col_num i h,lifted_fin,row]

theorem same_type (a : s.Right (c.len i) (row c f i)) (x y : X) :
    (s.code y).tag = (s.code x).tag ↔ SameType (c.absolute i) (lifted f) x y := by
  rw [a.same]
  have eq (x : X) (j : Nat) (h : j < c.len i) :
      delta (row c f i) x j = lifted f x ((c.lo i).val+j)-lifted f x (c.absolute i).lo := by
    rw [delta,in_abs j h,absolute]
    simp only [row,c.col_first,lifted_fin]
  constructor
  · intro all j h
    have hj : j-(c.lo i).val < c.len i := by
      have := c.last i
      unfold len;unfold Segment.In absolute at h;dsimp only at h;omega
    have t : (c.lo i).val ≤ j := h.1
    have k := all _ hj
    rw [eq _ _ hj,eq _ _ hj,Nat.add_sub_of_le t] at k
    exact k.symm
  intro e j hj
  rw [eq _ _ hj,eq _ _ hj]
  exact (e _ (to_abs hj)).symm

def riseTest (w : Nat) (v : Nat → Int) : Bool :=
  (List.range w).all fun x => (List.range w).all fun y => decide (x ≤ y → v x ≤ v y)

def turns (w : Nat) (s : Sheet X) (x y : Nat) : Bool :=
  !(riseTest w (diff s.rep x y) || riseTest w (diff s.rep y x))

theorem rise_iff (a : s.Right (c.len i) (row c f i)) (x y : X) :
    riseTest (c.len i) (diff s.rep (s.code x).tag (s.code y).tag) = true ↔
      (c.segment i).Rising (diff (row c f i) x y) := by
  have eq (j) (h : j < c.len i) :
      diff s.rep (s.code x).tag (s.code y).tag j =
        diff (row c f i) x y j - diff (row c f i) x y 0 := by
    simp only [diff,Sheet.rep,a.eq _ _ h,delta];omega
  simp only [riseTest,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro e j k _ jk top
    have h := indexIn.mp (show (c.segment i).In k from ⟨Nat.zero_le _,top⟩)
    have z := e j (Nat.lt_of_le_of_lt jk h) k h jk
    rw [eq _ (Nat.lt_of_le_of_lt jk h),eq _ h] at z
    omega
  intro e j hj k hk jk
  rw [eq _ hj,eq _ hk]
  exact Int.sub_le_sub_right (e j k (Nat.zero_le _) jk (indexIn.mpr hk).2) _

theorem turns_iff (a : s.Right (c.len i) (row c f i)) (x y : X) :
    turns (c.len i) s (s.code x).tag (s.code y).tag = true ↔
      (c.segment i).Turns (diff (row c f i) x y) := by
  have eq : (c.segment i).Rising (diff (row c f i) y x) ↔
      (c.segment i).Falling (diff (row c f i) x y) := by
    constructor <;> intro e j k h r t <;> have := e _ _ h r t <;> unfold diff at * <;> omega
  rw [turns,Bool.not_eq_true',←Bool.not_eq_true, Bool.or_eq_true,rise_iff a,rise_iff a,eq]
  rfl

theorem absolute_turn {x y : X} (h : (c.segment i).Turns (diff (row c f i) x y)) :
    (c.absolute i).Turns (diff (lifted f) x y) := by
  have le {j k} (a : (c.segment i).lo ≤ j) (b : j ≤ k) (d : k ≤ (c.segment i).hi) :
      (c.absolute i).lo ≤ (c.lo i).val+j ∧ (c.lo i).val+j ≤ (c.lo i).val+k ∧
        (c.lo i).val+k ≤ (c.absolute i).hi :=
    ⟨(to_abs (indexIn.mp ⟨a,Nat.le_trans b d⟩)).1,Nat.add_le_add_left b _,
      (to_abs (indexIn.mp ⟨Nat.le_trans a b,d⟩)).2⟩
  rintro (r|r)
  · apply h;left
    intro j k l jk t
    obtain ⟨a,b,d⟩ := le l jk t
    have u := r _ _ a b d
    unfold diff at u
    rw [in_abs j (indexIn.mp ⟨l,Nat.le_trans jk t⟩),in_abs j (indexIn.mp ⟨l,Nat.le_trans jk t⟩),
      in_abs k (indexIn.mp ⟨Nat.le_trans l jk,t⟩),in_abs k (indexIn.mp ⟨Nat.le_trans l jk,t⟩)] at u
    exact u
  apply h;right
  intro j k l jk t
  obtain ⟨a,b,d⟩ := le l jk t
  have u := r _ _ a b d
  unfold diff at u
  rw [in_abs j (indexIn.mp ⟨l,Nat.le_trans jk t⟩),in_abs j (indexIn.mp ⟨l,Nat.le_trans jk t⟩),
    in_abs k (indexIn.mp ⟨Nat.le_trans l jk,t⟩),in_abs k (indexIn.mp ⟨Nat.le_trans l jk,t⟩)] at u
  exact u

end Diameter.Cuts
