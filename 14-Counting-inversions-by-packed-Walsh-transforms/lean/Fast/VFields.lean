module

public import Fast.VRefine

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- At most one quarter of the field stores unresolved digits. -/
def spanBits (q : Slice) := q.L/4
def baseC (q : Slice) := 2^(3*spanBits q)

variable {q : Slice} {i j n d x : ℕ}

theorem span_pos (q : Slice) : 0 < spanBits q := by
  have := q.high.trans (q.h_le_a.trans q.a_le_L)
  unfold spanBits; omega

theorem span_small (q : Slice) : spanBits q ≤ q.L := Nat.div_le_self _ _
theorem base_pos (q : Slice) : 0 < baseC q := Nat.pow_pos (by decide)

theorem space (q : Slice) : 2^spanBits q*baseC q ≤ q.R := by
  rw [baseC,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold spanBits; omega)

theorem base_le (q : Slice) : baseC q ≤ q.R := by
  apply le_trans _ (space q)
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem base_dvd (q : Slice) : baseC q ∣ q.R :=
  Nat.pow_dvd_pow _ (by unfold spanBits; omega)

theorem room (h : d ≤ 2^spanBits q) : 2*(d*d) ≤ baseC q := by
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)).trans
  rw [baseC,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by have := span_pos q; omega)

theorem row_room (q : Slice) : q.s ≤ q.B := Nat.le_mul_of_pos_right _ q.sp

theorem lane_space (q : Slice) : q.s*q.L ≤ q.W := by
  rw [q.Wrow]; exact Nat.mul_le_mul_right _ (row_room q)

theorem field_slot (hi : i < q.s) (hj : j < q.B) : i*q.B+j < q.M := by
  have h := Nat.mul_le_mul_right q.B hi
  rw [Nat.succ_mul] at h
  unfold Slice.M; omega

theorem field_sum {u v w : ℕ} (hu : u ≤ q.R) (hv : v ≤ q.R) (hw : w ≤ q.M) :
    u+v+w < q.U := by
  have h : q.R ≤ 2^q.W := Nat.pow_le_pow_right (by decide) q.L_le_W
  have e := q.data_le
  have h' : 2^(2+q.W) < q.U := q.cap_lt (by have := q.Wp; omega)
  rw [pow_add] at h'
  norm_num at h'
  omega

def countGt (h z n t : ℕ) := ∑ j : Fin n, ind (t < get h z j.val)

theorem gt_bound (h z n t : ℕ) : countGt h z n t ≤ n := by
  apply (Finset.sum_le_sum (fun _ _ => ind_le _)).trans
  simp

def bump (q : Slice) (x v z n t : ℕ) :=
  x/baseC q*baseC q + (x + get q.L v t + countGt q.h z n t)%baseC q

theorem bump_bound (hx : x < q.R) (v z n t : ℕ) : bump q x v z n t < q.R := by
  have e : x/baseC q < q.R/baseC q := by
    rw [Nat.div_lt_iff_lt_mul (base_pos q),Nat.div_mul_cancel (base_dvd q)]
    exact hx
  have h := Nat.mul_le_mul_right (baseC q) e
  rw [Nat.div_mul_cancel (base_dvd q),Nat.succ_mul] at h
  exact (Nat.add_lt_add_left (Nat.mod_lt _ (base_pos q)) _).trans_le h

def changeRow (q : Slice) (i w z v : ℕ) :=
  join q.L fun j : Fin q.B =>
    bump q (get q.L w j.val) v z (i*q.B+j.val) (get q.h z (i*q.B+j.val))

def advance (q : Slice) (v z : ℕ) :=
  join q.L fun j : Fin q.s =>
    (get q.L v j.val + countGt q.h z q.M j.val)%baseC q

def carry (q : Slice) (b : ℕ) (xs : List ℕ) :=
  join q.L fun j : Fin q.s => greater b xs j.val % baseC q

theorem carry_empty (q : Slice) (b : ℕ) : carry q b [] = 0 := by
  simp [carry,join,greater]

theorem lane_fit (q : Slice) (x : ℕ) : x%baseC q < q.R :=
  (Nat.mod_lt _ (base_pos q)).trans_le (base_le q)

theorem carry_lt (q : Slice) (b : ℕ) (xs : List ℕ) : carry q b xs < q.U :=
  (join_lt (fun _ => lane_fit q _)).trans (q.cap_lt (by have := lane_space q; omega))

theorem carry_get (b : ℕ) (xs : List ℕ) (hi : i < q.s) :
    get q.L (carry q b xs) i = greater b xs i % baseC q :=
  get_join (fun _ => lane_fit q _) ⟨i,hi⟩

end Fast.Vec
