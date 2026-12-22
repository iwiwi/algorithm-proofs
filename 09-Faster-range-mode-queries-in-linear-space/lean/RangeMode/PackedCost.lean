module

public import RangeMode.PackedFields

@[expose] public section

/-! Separate word budgets for streaming construction, auxiliary space
and queries. The loop counts behind prepare are specified in the report.
Only queries are evaluated by the costed functions. -/
namespace RangeMode.Packed

def budget (n : Nat) := 2^(20*(n.log2+1))

namespace Plan

def prepare (z : Plan) (n : Nat) :=
  2^18 * (n.log2+1) * (z.N + z.Q*z.B*z.Q + z.Q*z.B*z.D +
    z.s*z.G*z.D + z.tabSpace + z.s*z.Q^2*z.D)
def scratch (z : Plan) := 2048*(z.Q*z.B)

theorem prepare_bound (z : Plan) (n : Nat) :
    z.prepare n ≤ 2^21*(n.log2+1)*(z.s*z.Q^2*z.D) := by
  let x := z.s*z.Q^2*z.D
  have h1 : z.F ≤ z.Q := by rw [z.q_eq]; exact Nat.le_mul_of_pos_right _ z.tpos
  have h2 : z.N ≤ z.Q^2 := by rw [N,Nat.pow_two]; exact Nat.mul_le_mul h1 h1
  have h3 : z.Q*z.B*z.Q ≤ x := by
    calc
      _ = z.F*z.Q*z.D := by rw [z.cover]; ac_rfl
      _ ≤ z.Q^2*z.D := Nat.mul_le_mul_right _
        (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ h1)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ z.sp)
  have h4 : z.s*z.G*z.D ≤ x := by
    unfold x
    rw [Nat.mul_assoc,Nat.mul_assoc z.s]
    exact Nat.mul_le_mul_left _ (Nat.le_trans z.mw (Nat.le_trans h2
      (Nat.le_mul_of_pos_right _ z.dp)))
  have h5 := Nat.mul_le_mul_left (z.Q*z.B) (Nat.le_trans z.df h1)
  have h6 := Nat.le_trans h2 (Nat.le_trans (Nat.le_mul_of_pos_left _ z.sp)
    (Nat.le_mul_of_pos_right _ z.dp))
  have h7 := z.tab_size
  have h8 := Nat.mul_le_mul_left (2^18*(n.log2+1))
    (show z.N+z.Q*z.B*z.Q+z.Q*z.B*z.D+z.s*z.G*z.D+z.tabSpace+x ≤ 8*x by omega)
  apply Nat.le_trans h8
  rw [← Nat.mul_assoc,Nat.mul_right_comm (2^18),show 2^18*8 = 2^21 by decide]
  exact Nat.le_refl _

end Plan

namespace Scale

theorem space {n : Nat} {z : Plan} (h : Scale n z) :
    z.words n ≤ 333*n ∧ z.scratch ≤ 8192*n := by
  have hn := h.hn
  have hx := h.high
  have hw := z.size n
  have hd := z.sq_le
  unfold Plan.scratch
  omega

theorem capacity {n : Nat} {z : Plan} (h : Scale n z) :
    z.N*z.N+100*z.N+z.words n+z.scratch < budget n := by
  let L := n.log2+1
  have hp : n < 2^L := Nat.lt_log2_self
  have h1 : 0 < 2^L := Nat.pow_pos (by decide)
  have h2 : 2^L ≤ 2^L*2^L := Nat.le_mul_of_pos_right _ h1
  have h3 := h.high
  have h4 := Nat.mul_le_mul (by omega : z.N ≤ 4*2^L) (by omega : z.N ≤ 4*2^L)
  rw [Nat.mul_mul_mul_comm] at h4
  have h5 := h.space
  have h6 : 2^18*(2^L*2^L) ≤ budget n := by
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
  omega

theorem room {n : Nat} {z : Plan} (h : Scale n z) : z.Room (budget n) := by
  have hh := h.capacity
  unfold Plan.Room; omega

theorem factors {n : Nat} {z : Plan} (h : Scale n z) :
    z.s ≤ n.log2+1 ∧ z.t ≤ n.log2+1 ∧ n.log2+1 ≤ 4096*z.W := by
  have h1 := h.lower
  have h2 := h.upper
  have h3 := h.wide
  have h4 := z.head
  have h5 := z.tw
  unfold Plan.s; omega

theorem prep {n : Nat} {z : Plan} (h : Scale n z) :
    z.prepare n ≤ 2^23*n*z.D*(n.log2+1)^4 := by
  obtain ⟨hs,ht,_⟩ := h.factors
  apply Nat.le_trans (z.prepare_bound n)
  rw [z.q2]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs
    (Nat.mul_le_mul h.high (Nat.pow_le_pow_left ht 2)))))
  rw [show 2^23 = 2^21*4 by decide]
  rw [Nat.pow_succ (n.log2+1) 3,Nat.pow_succ (n.log2+1) 2]
  exact Nat.le_of_eq (by ac_rfl)

theorem rate {n : Nat} {z : Plan} (h : Scale n z) :
    z.B*(n.log2+1) ≤ 8192*z.D*((n.log2+1).log2+1) := by
  calc
    _ ≤ z.B*(4096*z.W) := Nat.mul_le_mul_left _ h.factors.2.2
    _ = 4096*z.D*z.H := by rw [z.d_eq,z.lanes]; ac_rfl
    _ ≤ 4096*z.D*(2*((n.log2+1).log2+1)) := Nat.mul_le_mul_left _ h.thin
    _ = _ := by rw [← Nat.mul_assoc,Nat.mul_right_comm _ z.D]

theorem rate_sq {n : Nat} {z : Plan} (h : Scale n z) :
    (8000*z.B)^2*(n.log2+1)^2 ≤ 2^54*n*((n.log2+1).log2+1)^2 := by
  rw [← Nat.mul_pow,Nat.mul_assoc]
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.rate) 2)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_two z.D,← h.flat,← Plan.N]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ h.high)))
  calc
    _ = (8000^2*8192^2*4)*n*((n.log2+1).log2+1)^2 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Scale
end RangeMode.Packed
