module
public import Two.Frontier.CampusCode

@[expose] public section
namespace Two.Campus
open Machine Cell Clock

/-- One startup allowance per arena, plus the cumulative charges
of all updates and count queries on that arena. -/
def rate (k : Nat) := 2*k*100000000^50*100000000^4 + k
def basis (n k : Nat) := rate k * L n^6
def slice (n k : Nat) := rate k * L n^9
def full (n k : Nat) := (8*rate k) * L n^9
def occupied (n k : Nat) (z : Campus) :=
  2*factor n k*z.spend + startup n k*(z.m+1)
def credit (n k : Nat) (z : Campus) :=
  basis n k*(z.m+1) + 4*(slice n k*z.age)

variable {n k r i b d used spent : Nat} {z y : Campus} {s : List Job} {u : Request}

theorem slice_factor (n k : Nat) : factor n k≤slice n k :=
  raise n (Nat.le_add_left ..) (by decide)

theorem full_factor (n k : Nat) : 8*slice n k≤full n k := by
  rw [full,Nat.mul_assoc]
  exact Nat.le_refl _

theorem basis_le (n k : Nat) : basis n k ≤ slice n k :=
  raise n (Nat.le_refl _) (by decide)

theorem phase (k t e : Nat) (small : i≤n) (lo : 6≤5+e) (hi : e≤4) :
    2*factor n k*amp (H i) 50 e t + startup n k*t ≤ rate k*L n^(5+e)*t := by
  rw [rate,Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add
  · rw [amp,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have w : H i ≤ 100000000 * L n := Nat.mul_le_mul_left _ (monotone small)
    have a := Nat.pow_le_pow_left w e
    rw [Nat.mul_pow] at a
    have b := Nat.le_trans a (Nat.mul_le_mul_right (L n ^ e)
      (Nat.pow_le_pow_right (by decide) hi))
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (100000000^50) b)) ?_
    rw [Nat.pow_add,factor]
    exact Nat.le_of_eq (by ac_rfl)
  exact Nat.mul_le_mul_right _ (raise n (Nat.le_refl _) lo)

theorem Stable.lived (v : z.Stable) (small : z.m≤n) (k : Nat) :
    Campus.occupied n k z ≤ basis n k*(z.m+1) + slice n k*z.age := by
  have x : 2*factor n k*amp (H z.m) 50 1 (z.m+1)+startup n k*(z.m+1)≤
      basis n k*(z.m+1) := phase k _ 1 small (by decide) (by decide)
  have y : 2*factor n k*amp (H z.m) 50 4 z.age+startup n k*z.age≤
      slice n k*z.age := phase k _ 4 small (by decide) (by decide)
  have a := Nat.mul_le_mul_left (2*factor n k) v.spend
  rw [Nat.mul_add] at a
  unfold occupied
  omega

theorem Stable.credit (v : z.Stable) (small : z.m≤n) (k : Nat) :
    occupied n k z ≤ Campus.credit n k z := by
  have := v.lived small k
  unfold Campus.credit
  omega

theorem Stable.peak (v : z.Stable) (small : z.m≤n) (k : Nat) :
    occupied n k z ≤ 2*(slice n k*(n+1)) := by
  have b : z.limit ≤ 2*(n+1) := Nat.le_trans (save _ _ v.live)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ small))
  have q := Nat.mul_le_mul_left (slice n k) b
  rw [Nat.mul_left_comm] at q
  have a := Nat.mul_le_mul_right (z.m+1) (basis_le n k)
  have := v.lived small k
  rw [limit,Clock.limit,Nat.mul_add] at q
  omega

theorem Stable.openPeak (v : z.Stable) (small : z.m≤n) (k : Nat) :
    occupied n k z ≤ full n k*(n+1) := by
  have h := Nat.mul_le_mul_right (n+1) (full_factor n k)
  rw [Nat.mul_assoc] at h
  have := v.peak small k; omega

theorem keep_credit (z : Campus) (u : Request) (n k : Nat) :
    credit n k (z.next u) ≤ credit n k z + full n k := by
  have a := full_factor n k
  simp only [credit,next,Nat.mul_succ]
  omega

theorem keep_used (z : Campus) (u : Request) (v : z.Stable)
    (a : RawLegal z.book.pool u) (r : z.stay)
    (old : used ≤ occupied n k z) (w : spent≤factor n k*z.charge u)
    (q : d≤factor n k) :
    used+spent+d ≤ occupied n k (z.next u) := by
  have p : 1≤z.charge u := by
    rw [charge,ite_eq_left r]
    exact Nat.le_trans (v.update a).cost (Nat.le_add_right ..)
  have := Nat.le_mul_of_pos_right (factor n k) p
  unfold occupied at *
  have s : (z.next u).m = z.m := rfl
  rw [s]
  rw [← v.delta a r,Nat.mul_add,Nat.mul_assoc 2 (factor n k) (z.charge u)]
  omega

theorem renew_peak (v : z.Stable) (a : z.m≤n) (q : y.Stable) (b : y.m≤n)
    (h : used≤occupied n k z) (p : spent≤factor n k*(z.m+1)) (w : d≤occupied n k y) :
    used+spent+d≤full n k*(n+1) := by
  have := v.peak a k
  have := q.peak b k
  have p : factor n k*(z.m+1) ≤ slice n k*(n+1) :=
    Nat.mul_le_mul (slice_factor n k) (Nat.succ_le_succ a)
  have z := Nat.mul_le_mul_right (n+1) (full_factor n k)
  rw [Nat.mul_assoc] at z
  omega

theorem renew_credit (v : z.Stable) (a : z.m≤n) (e : ¬z.stay)
    (small : y.m+1≤2*(z.m+1)) (zero : y.age=0)
    (h : used≤occupied n k z) (p : spent≤factor n k*(z.m+1)) :
    used+spent+credit n k y ≤ credit n k z + full n k := by
  have u := v.lived a k
  have f := Nat.mul_le_mul_right (z.m+1) (slice_factor n k)
  have j := Nat.mul_le_mul_left (slice n k) small
  rw [Nat.mul_left_comm] at j
  have x : z.m+1 ≤ z.age+1 := Nat.le_of_not_lt e
  have t := Nat.mul_le_mul_left (slice n k) x
  rw [Nat.mul_succ _ z.age] at t
  have q := full_factor n k
  have := Nat.mul_le_mul_right (y.m+1) (basis_le n k)
  rw [credit,zero,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,credit]
  omega

end Two.Campus
