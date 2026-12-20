module

public import Interval.LiveTheorem

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

/- Numeric bounds depend only on capacity. The lifetime of the
sequence and the order type of the endpoints play no role. -/
def span (n : Nat) := K*n^4
def width (n : Nat) := 80+4*(n.log2+1)

theorem binary (n : Nat) : span n < 2^width n := by
  unfold span width
  rw [Nat.pow_add,Nat.mul_comm 4,Nat.pow_mul]
  have a := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 4 ≠ 0)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold K; decide : K ≤ 2^80))
    (Nat.mul_lt_mul_of_pos_left a (Nat.pow_pos (by decide)))

variable {n i j a b u v : Nat} {w : Params}

theorem powers (p : 0 < n) :
    1 ≤ n ∧ n ≤ n^2 ∧ n^2 ≤ n^3 ∧ n^3 ≤ n^4 := by
  exact ⟨p,by simpa using Nat.pow_le_pow_right p (by decide : 1 ≤ 2),
    Nat.pow_le_pow_right p (by decide),Nat.pow_le_pow_right p (by decide)⟩

theorem product (x : a ≤ u*n^i) (y : b ≤ v*n^j) : a*b ≤ u*v*n^(i+j) :=
  Nat.le_trans (Nat.mul_le_mul x y) (by rw [Nat.pow_add,Nat.mul_mul_mul_comm]; exact Nat.le_refl _)

theorem credit {t : Tree τ} (bal : t.balanced) :
    t.credit ≤ (2*t.height)*t.size := by
  induction t with
  | empty => simp [Tree.credit]
  | node n x l r il ir =>
    obtain ⟨size,_,_,a,b⟩ := bal
    let H := max l.height r.height
    have lcost := Nat.le_trans (il a) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.le_max_left l.height r.height)))
    have rcost := Nat.le_trans (ir b) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.le_max_right l.height r.height)))
    rw [Tree.credit,Tree.height,Tree.size,size,Nat.mul_add 2,
      Nat.add_mul,Nat.mul_add (2*max _ _),Nat.mul_add (2*max _ _),Nat.mul_one]
    unfold Tree.skew
    omega

theorem fund_bound (d : Nat) (s : Frames τ) :
    fund d s ≤ Direct.reserve d 0 * weight s := by
  induction s with
  | nil => simp [fund,weight]
  | cons b bs ih =>
    have p : Direct.reserve d b.rank ≤ Direct.reserve d 0 :=
      Nat.mul_le_mul_right _ (by omega : d+1-b.rank ≤ d+1-0)
    rw [fund,weight,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ p) ih

theorem reserves (tight : Narrow w) : Direct.reserve w.w 0 ≤ 4100*w.n^2 := by
  have a := narrow_line tight
  have b : 2*Direct.factor w.w+2 ≤ 2050*w.n^1 := by
    have := w.pos
    unfold Direct.factor line at *
    rw [Nat.pow_one]; omega
  have e : w.w+1-0 ≤ 2*w.n^1 := by rw [Nat.pow_one]; exact a
  exact product e b

theorem allowance {s : Core τ} {xs : Pool τ.T} {X : Times τ} {age cash : Nat}
    (active : Active w X age s xs cash) (young : age ≤ w.n) (tight : Narrow w) :
    cash ≤ 2000000*w.n^3 := by
  have sizes := powers w.pos
  have bound := narrow_line tight
  have two : s.tree.size ≤ 2*w.n^1 := by have := active.size; rw [Nat.pow_one]; omega
  have depth : 2*s.tree.height ≤ 24*w.n^1 := by
    have := active.short young
    unfold line Direct.height at *
    rw [Nat.pow_one]; omega
  have mass : s.tree.credit ≤ 48*w.n^2 :=
    Nat.le_trans (credit active.balanced) (product depth two)
  have rate : 2*rebuildRate w ≤ 32768*w.n^1 := by
    unfold rebuildRate
    rw [Nat.pow_one]; omega
  have weightBound : weight s.frames ≤ 5*w.n^1 := by
    rw [active.room,Nat.pow_succ,Nat.pow_one]
    unfold Narrow at tight
    omega
  have capital : fund w.w s.frames ≤ 20500*w.n^3 :=
    Nat.le_trans (fund_bound _ _) (product (reserves tight) weightBound)
  have cost : tilt w s.tree ≤ 1572864*w.n^3 := product rate mass
  have a : Direct.factor w.w ≤ 1024*w.n^1 := by
    rw [Nat.pow_one]; unfold Direct.factor line at *; omega
  have b : age ≤ 1*w.n^1 := by simpa using young
  have charge : Direct.factor w.w*age ≤ 1024*w.n^2 := product a b
  obtain ⟨_,_,_,_,eq⟩ := active.ledger
  unfold account backing at eq
  rw [Nat.pow_one] at two
  omega

end Width
end Interval.Live
