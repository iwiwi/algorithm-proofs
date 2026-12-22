module

public import RangeMode.AgPalette

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Common accounting for small tables shared across the large input. -/
def near (a : Band.Params) (k : Nat) := a.W*a.Z^k

theorem LZ (a : Band.Params) : a.L≤a.Z := a.scope
theorem powerN (a : Band.Params) {k : Nat} (h : k≤1024) : a.Z^k≤a.N :=
  Nat.le_trans (a.power h) (Nat.le_trans a.strong (Nat.le_trans a.BQ a.QN))
theorem NN (a : Band.Params) : 2≤a.N :=
  Nat.le_trans (Nat.le_trans (by decide) a.wide) (ZN a)
theorem twoZ (a : Band.Params) : 2≤a.Z := Nat.le_trans (by decide) a.wide
theorem Wp (a : Band.Params) : 0<a.W := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) a.NW
theorem near_mono (a : Band.Params) {i j : Nat} (h : i≤j) : near a i≤near a j :=
  Nat.mul_le_mul_left _ (a.power h)
theorem W_near (a : Band.Params) (k : Nat) : a.W≤near a k :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos a.zp)
theorem near_add (a : Band.Params) (i j : Nat) : near a i*a.Z^j=near a (i+j) := by
  rw [near,near,Nat.pow_add,Nat.mul_assoc]
theorem near_step (a : Band.Params) {k n t i : Nat} (hn : n≤near a k) (ht : t≤a.Z^i) :
    steps n t ≤ near a (k+(i+1)) := by
  rw [←near_add,Nat.pow_succ]; exact step_le (twoZ a) hn ht (Nat.pow_pos a.zp)
theorem Qsq (a : Band.Params) : a.Q*a.Q≤near a 4 := by
  rw [a.area]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.mul_le_mul a.tiny (Nat.mul_le_mul (Nat.le_trans a.wt a.tiny)
    (Nat.pow_le_pow_left a.tiny 2)))
  exact Nat.le_of_eq (by rw [← Nat.pow_succ',← Nat.pow_succ'])
theorem dQ (a : Band.Params) : a.d*a.Q≤near a 4 :=
  Nat.le_trans (Nat.mul_le_mul_right _ a.dq) (Qsq a)
theorem step_by (a : Band.Params) {j k n t : Nat} (hn : n≤a.Z^j) (ht : t≤a.Z^k) :
    steps n t ≤ a.Z^(j+(k+1)) := by
  rw [Nat.pow_add,Nat.pow_succ]; exact step_le (twoZ a) hn ht (Nat.pow_pos a.zp)
theorem scale_by (a : Band.Params) {k n t b : Nat} (hn : n≤b) (ht : t≤a.Z^k) :
    steps n t ≤ b*a.Z^(k+1) := by
  rw [Nat.pow_succ]; exact step_le (twoZ a) hn ht (Nat.pow_pos a.zp)
theorem factorZ (a : Band.Params) {k n : Nat} (h : n≤a.Z^k) :
    8*n+1≤a.Z^(k+1) := by
  have := Nat.pow_pos (n:=k) a.zp
  have he := Nat.mul_le_mul_left (a.Z^k) a.wide
  rw [Nat.pow_succ]; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {x : I → Nat}

theorem Scalars.boundN (p : Scalars e a) {k : Nat} (hk : k≤19)
    (hx : ∀ i, x i≤(a i).N^k) : Word e x :=
  p.word (fun i => Nat.lt_of_le_of_lt (hx i) (limbs hk))

theorem Scalars.broad (p : Scalars e a)
    (hx : ∀ i, x i≤8192*(a i).N) : Word e x :=
  p.word (fun i => Nat.lt_of_le_of_lt (hx i) (headroom _))

theorem Scalars.logBits (p : Scalars e a) :
    Word e (fun i => 2^((a i).L+1)) :=
  p.word (fun i => within (by have := large (a i); omega))

end RangeMode.AG
