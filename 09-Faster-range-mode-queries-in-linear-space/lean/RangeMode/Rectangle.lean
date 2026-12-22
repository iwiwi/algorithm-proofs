module

public import RangeMode.Reversal

@[expose] public section

namespace RangeMode.Patch
open Probe

def square (q : Nat) (f : Nat → Nat → Nat) :=
  total q fun i => total q (f i)

theorem square_le {q : Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i < q, ∀ j < q, f i j ≤ g i j) : square q f ≤ square q g :=
  total_le fun i hi => total_le (h i hi)

theorem square_add (q : Nat) (f g : Nat → Nat → Nat) :
    square q (fun i j => f i j + g i j) = square q f + square q g := by
  simp only [square,total_add]

theorem square_const (q c : Nat) : square q (fun _ _ => c) = q^2*c := by
  simp only [square,total_const,Nat.pow_two,Nat.mul_assoc]

theorem square_scale (q a : Nat) (f : Nat → Nat → Nat) :
    square q (fun i j => a*f i j) = a*square q f := by
  simp only [square,total_scale]

theorem square_flip (q n : Nat) (f : Nat → Nat → Nat → Nat) :
    square q (fun i j => total n (f i j)) = total n (fun u => square q (fun i j => f i j u)) := by
  unfold square
  simp only [total_flip q n]

theorem square_unique {q : Nat} {g : Nat → Nat → Bool}
    (h : ∀ i < q, ∀ j < q, ∀ x < q, ∀ y < q,
      g i j = true → g x y = true → i = x ∧ j = y) :
    square q (fun i j => bit (g i j)) ≤ 1 := by
  let row := fun i => (List.range q).any (g i)
  have hr : ∀ i, row i = true ↔ ∃ j < q, g i j = true := by
    intro i; simp [row]
  have hu : total q (fun i => bit (row i)) ≤ 1 := by
    apply total_single
    intro i hi x hx a b
    obtain ⟨j,hj,h1⟩ := (hr _).mp a
    obtain ⟨y,hy,h2⟩ := (hr _).mp b
    exact (h i hi j hj x hx y hy h1 h2).1
  apply Nat.le_trans _ hu
  apply total_le
  intro i hi
  cases hr' : row i with
  | false =>
    have hs : ∀ j < q, g i j = false := by
      intro j hj
      cases h1 : g i j
      · rfl
      · exact ((hr i).mpr ⟨j,hj,h1⟩).symm.trans hr'
    rw [total_eq_zero hs]; exact Nat.zero_le _
  | true =>
    exact total_single (fun j hj y hy h1 h2 => (h i hi j hj i hi y hy h1 h2).2)

theorem square_count {q M : Nat} {g : Nat → Nat → Bool} {key : Nat → Nat → Nat}
    (size : ∀ i < q, ∀ j < q, g i j = true → key i j < M)
    (uniq : ∀ i < q, ∀ j < q, ∀ x < q, ∀ y < q,
      g i j = true → g x y = true → key i j = key x y → i = x ∧ j = y) :
    square q (fun i j => bit (g i j)) ≤ M := by
  have he : ∀ i < q, ∀ j < q, bit (g i j) ≤
      total M (fun u => bit (g i j && decide (key i j = u))) := by
    intro i hi j hj
    cases h : g i j
    · exact Nat.zero_le _
    · simp only [Bool.true_and,Mix.indicator (size i hi j hj h)]
      exact Nat.le_refl _
  apply Nat.le_trans (square_le he)
  rw [square_flip]
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.mul_one M))
  apply total_bound
  intro u _
  apply square_unique
  intro i hi j hj x hx y hy a b
  simp at a b
  exact uniq _ hi _ hj _ hx _ hy a.1 b.1 (a.2.trans b.2.symm)

structure Interval where
  start : Nat
  len : Nat
deriving Repr

def Interval.In (I : Interval) (i : Nat) := I.start ≤ i ∧ i < I.start+I.len

structure Rect where
  rows : Interval
  cols : Interval
  label : Nat
deriving Repr

def Rect.area (R : Rect) := R.rows.len * R.cols.len
def Rect.active (R : Rect) (i j : Nat) :=
  decide (R.rows.start ≤ i ∧ i < R.rows.start+R.rows.len ∧
          R.cols.start ≤ j ∧ j < R.cols.start+R.cols.len)

def Rect.useful (R : Rect) (p i j : Nat) :=
  R.active i j && decide (value p i j = R.label)

/-- Any data-dependent rectangle with one prescribed number covers
at most four plus four times area/2^p of the important pairs. -/
theorem dispersion (q p : Nat) (R : Rect) :
    2^p * square q (fun i j => bit (R.useful p i j)) ≤ 4*2^p + 4*R.area := by
  obtain ⟨u,v,hp,hg⟩ := choose_grid p R.rows.len R.cols.len
  let f i := i/2^u - R.rows.start/2^u
  let g j := j/2^v - R.cols.start/2^v
  let W := slots R.cols.len (2^v)
  apply Nat.le_trans _ hg
  apply Nat.mul_le_mul_left
  apply square_count (key := fun i j => Mix.join W (f i) (g j))
  · intro i _ j _ h
    simp [Rect.useful,Rect.active] at h
    exact Mix.join_lt (slot_lt (Nat.pow_pos (by decide)) h.1.1 h.1.2.1)
      (slot_lt (Nat.pow_pos (by decide)) h.1.2.2.1 h.1.2.2.2)
  · intro i _ j _ x _ y _ a b he
    simp [Rect.useful,Rect.active] at a b
    obtain ⟨hs,ht⟩ := Mix.join_eq
      (slot_lt (a := 2^v) (Nat.pow_pos (by decide)) a.1.2.2.1 a.1.2.2.2)
      (slot_lt (Nat.pow_pos (by decide)) b.1.2.2.1 b.1.2.2.2) he
    have hl := index_eq a.1.1 b.1.1 hs
    have hr := index_eq a.1.2.2.1 b.1.2.2.1 ht
    apply aligned hl hr
    rw [← hp,a.2,b.2]

theorem all_rectangles (q p : Nat) (L : List Rect) :
    2^p * square q (fun i j => (L.map (fun R => bit (R.useful p i j))).sum)
    ≤ 4*2^p * L.length + 4*(L.map Rect.area).sum := by
  induction L with
  | nil => simp [square_const]
  | cons R L ih =>
    have hh := dispersion q p R
    simp only [List.map_cons,List.sum_cons,List.length_cons,square_add,Nat.mul_add,
      Nat.mul_one]
    omega

end RangeMode.Patch
