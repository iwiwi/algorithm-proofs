module
public import Two.Frontier.RepairMany

@[expose] public section

namespace Two

open Keys

def cross (P : Int) (a b : Int → Int) (y : Int) :=
  min (a (adj P b y)) (b (adj P b y))

variable {P x y : Int} {a b A B : Int → Int} {s t k l : Keys}

theorem Circle.max (m : Circle P a) (n : Circle P b) : Circle P (fun x => max (a x) (b x)) where
  mono e := Int.max_le.mpr ⟨Int.le_trans (m.mono e) (Int.le_max_left ..),
    Int.le_trans (n.mono e) (Int.le_max_right ..)⟩
  shift x d hd := by rw [m.shift _ _ hd,n.shift _ _ hd]; omega

theorem Circle.min (m : Circle P a) (n : Circle P b) : Circle P (fun x => min (a x) (b x)) where
  mono e := Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left ..) (m.mono e),
    Int.le_trans (Int.min_le_right ..) (n.mono e)⟩
  shift x d hd := by rw [m.shift _ _ hd,n.shift _ _ hd]; omega

theorem cross_circle (hp : 0 < P) (m : Circle P a) (n : Circle P b) :
    Circle P (cross P a b) := (n.adjoint hp).cat (m.min n)

/-- If both cuts are attained, an intermediate old level must itself change. -/
theorem Release.pass (m : Circle P a) (u : Circle P A)
    (r : Release P k a A) {x z : Int} (lo : a x < a z) (hi : a z < A x) :
    repeats P k (a z) := by
  have d : x ≤ z := Int.le_of_not_gt fun t => by have := m.mono (Int.le_of_lt t); omega
  exact r.whereAt _ (Int.ne_of_lt (Int.lt_of_lt_of_le hi (u.mono d)))

/-- The cross image is itself local under edits of either operand. -/
def shiftCross (P : Int) (a b : Int → Int) (k l : Keys) :=
  (k.union l).union (transmit P (cross P a b) l)

theorem Release.crossShift (hp : 0 < P) (m : Circle P a) (n : Circle P b)
    (v : Circle P B) (r : Release P k a A) (s : Release P l b B) :
    ShiftOn P (shiftCross P a b k l) (cross P a b) (cross P A B) := by
  intro y h
  unfold repeats shiftCross
  rw [mem_union,mem_union]
  by_cases e : adj P b y = adj P B y
  · let z := adj P b y
    unfold cross at h ⊢
    rw [← e] at h
    have := r.le z
    have := s.le z
    left
    change min (a z) (b z) ≠ min (A z) (B z) at h
    rcases Int.le_total (a z) (b z) with le|le
    · by_cases q : a z = A z
      · omega
      left; rw [Int.min_eq_left le]; exact r.whereAt _ q
    · by_cases q : b z = B z
      · omega
      right; rw [Int.min_eq_right le]; exact s.whereAt _ q
  right
  have w := ShiftOn.adj hp n v s _ e
  obtain ⟨z,hz,eq⟩ := (mem_image ..).mp w
  exact (mem_image ..).mpr ⟨_,hz,(m.min n).congr eq⟩

end Two
