module

public import Convolution.Fixed.CodeCost
public import Convolution.ProbeCost
public import Convolution.Number.Phase
public import Convolution.Number.Supply

@[expose] public section
set_option autoImplicit false

/-! A simultaneous equality query. Each cell stands for one prefix cut
and one suffix output. On the full cube the target Z can vary arbitrarily
with the output mask. -/

namespace MSSC

structure Chart where
  plan : SplitPlan
  b : Nat
  X : Table
  Y : Table
  Z : Table

def Cell.output (z : Cell) := cup z.1.1 z.1.2 ++ z.2
def Cell.left (z : Cell) (u : Pair) := z.1.1 ++ u.1
def Cell.right (z : Cell) (u : Pair) := z.1.2 ++ u.2

namespace Chart

def n (q : Chart) := q.plan.n

def bounded (q : Chart) := ∀ a,
    (q.X a).natAbs ≤ 2^q.b ∧ (q.Y a).natAbs ≤ 2^q.b ∧ (q.Z a).natAbs ≤ 2^q.b

def low (q : Chart) := 2^(q.b+2)
def domain (q : Chart) (k : Nat) := (cells q.plan.m q.plan.d k).filter (eligible q.plan.A q.plan.B)
def x (q : Chart) (z : Cell) (u : Pair) := q.X (z.left u)
def y (q : Chart) (z : Cell) (u : Pair) := q.Y (z.right u)
def target (q : Chart) (z : Cell) := q.Z z.output
def residual (q : Chart) (z : Cell) (u : Pair) := q.x z u + q.y z u - q.target z
def test (q : Chart) (L : Nat) (z : Cell) (u : Pair) : Prop :=
  (L:Int) ∣ q.residual z u
instance (q : Chart) (L : Nat) (z : Cell) (u : Pair) : Decidable (q.test L z u) := by
  unfold test; infer_instance

def moment (q : Chart) (L r t : Nat) (z : Cell) :=
  total (cuts z.2 q.plan.x) fun u =>
    if q.test L z u then (q.x z u)^r * (q.y z u)^t else 0

def count (q : Chart) (z : Cell) :=
  total (cuts z.2 q.plan.x) fun u => if q.x z u + q.y z u = q.target z then 1 else 0

variable {q : Chart} {z : Cell} {u : Pair} {k : Nat}

theorem low_pos (q : Chart) : 0 < q.low := Nat.pow_pos (by decide)

theorem residual_le (h : q.bounded) (z : Cell) (u : Pair) : (q.residual z u).natAbs ≤ q.low := by
  have hx : (q.x z u).natAbs ≤ 2^q.b := (h _).1
  have hy : (q.y z u).natAbs ≤ 2^q.b := (h _).2.1
  have hz : (q.target z).natAbs ≤ 2^q.b := (h _).2.2
  unfold low residual
  rw [Nat.pow_add]
  omega

theorem lengths_at (hz : z ∈ q.domain k) (hu : u ∈ splits z.2) :
    z.left u ∈ cube q.n ∧ z.right u ∈ cube q.n ∧ z.output ∈ cube q.n := by
  obtain ⟨h,hs,_⟩ := mem_cells.mp (List.mem_filter.mp hz).1
  have he := row_lengths h
  have hl := (cut_of_mem hu).len
  simp only [Cell.left,Cell.right,Cell.output,mem_cube,List.length_append,he.1,he.2,
    (mem_rows.mp h).1,hl.1,hl.2,hs,SplitPlan.dim,Chart.n,and_self]

theorem output_valid (hz : z ∈ q.domain k) : z.output ∈ cube q.n := by
  obtain ⟨h,hs,_⟩ := mem_cells.mp (List.mem_filter.mp hz).1
  simp only [Cell.output,mem_cube,List.length_append,(mem_rows.mp h).1,hs,SplitPlan.dim,Chart.n]

theorem always (q : Chart) (L : Nat) (z : Cell) (u : Pair)
    (he : q.x z u + q.y z u = q.target z) : q.test L z u := by
  simp [test,residual,he]

def bound (q : Chart) := q.n + q.b
def cap (q : Chart) (k : Nat) := min k q.plan.capacity
theorem cap_eq (q : Chart) (hk : k = q.plan.k) : q.cap k = q.plan.capacity :=
  Nat.min_eq_right (Nat.le_trans q.plan.capacity_le (Nat.le_of_eq hk.symm))

def primesFor (q : Chart) (k : Nat) := pool q.bound (span (q.cap k))
def limit (q : Chart) (k : Nat) := ceiling q.bound (span (q.cap k))

def legal (q : Chart) (k : Nat) (l : List Nat) : Prop :=
  ∀ p ∈ l, p ∈ q.primesFor k

theorem prime_limits {p : Nat} (h : p ∈ q.primesFor k) :
    Prime p ∧ factor (q.cap k) ≤ p ∧ p < q.limit k := by
  simp only [primesFor,pool,primes,List.mem_filter,List.mem_range,decide_eq_true_eq] at h
  exact ⟨h.1.2,h.2,h.1.1⟩

theorem legal.prime {l : List Nat} (h : q.legal k l) : ∀ p ∈ l, Prime p :=
  fun p hp => (prime_limits (h p hp)).1

theorem legal.pos {l : List Nat} (h : q.legal k l) : 0 < l.prod := prod_pos h.prime

theorem legal.upper {l : List Nat} (h : q.legal k l) : l.prod ≤ (q.limit k)^l.length :=
  prod_below fun p hp => Nat.le_of_lt (prime_limits (h p hp)).2.2

theorem legal.lower {l : List Nat} (h : q.legal k l) : 2^(span (q.cap k) * l.length) ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.pow_add,List.prod_cons,Nat.mul_comm a]
    exact Nat.mul_le_mul (ih (fun p hp => h p (List.mem_cons_of_mem a hp)))
      (prime_limits (h a (List.mem_cons_self ..))).2.1

end Chart

def powerTable (n r : Nat) (f : Table) :=
  support (cube n) (fun v => (f v)^r)

def keyed (n L : Nat) (w : Weights) (f : Table) :=
  support (cube n) (fun v => (f v + phase w v) % (L:Int))

/-- The code and ambient width are fixed throughout the phase search. -/
structure Frame where
  q : Chart
  k : Nat
  i : Nat

namespace Frame

def m (a : Frame) := a.q.plan.m
def p (a : Frame) := a.q.plan.p
def d (a : Frame) := a.q.plan.d
def e (a : Frame) := min (a.q.cap a.k) (span (a.q.cap a.k)*a.i)
def w (a : Frame) := extraBits a.q.bound * a.i + 1
def width (a : Frame) := a.e + a.w
def t (a : Frame) := a.q.plan.address a.e
def code (a : Frame) := matrix a.m a.t
def D (a : Frame) (v : Mask) := shift a.code v
def domain (a : Frame) := cells a.m a.d a.k
def suffixes (a : Frame) := chosen a.d a.k a.q.plan.x

theorem len (a : Frame) : a.code.length = a.m := matrix_length ..
theorem dim (a : Frame) (v : Mask) : (a.D v).length = a.m :=
  (shift_length ..).trans a.len
theorem nominal (a : Frame) : a.e ≤ a.k := Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
theorem compressed (a : Frame) : a.e ≤ a.q.plan.capacity :=
  Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..)
theorem lengthSum (a : Frame) : a.m + a.d = a.q.n := a.q.plan.dim

def probe (a : Frame) (L : Nat) (W : Weights) (r t : Nat) (offset : Int) : Probe :=
  ⟨a.m,a.q.plan.A,a.q.plan.B,a.q.plan.x,a.d,a.k,a.t,Nat.le_trans (Nat.sub_le _ _) a.nominal,
    a.width,Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _),
    keyed a.q.n L W a.q.X,keyed a.q.n L W a.q.Y,keyed a.q.n L W a.q.Z,
    powerTable a.q.n r a.q.X,powerTable a.q.n t a.q.Y,offset⟩

def fits (a : Frame) (L : Nat) := 0 < L ∧ 2*L ≤ 2^a.width

def amplitude (a : Frame) (L : Nat) (W : Weights) : Prop :=
  a.fits L ∧ W.length = a.m

theorem room {a : Frame} (hi : a.i ≤ steps) {l : List Nat}
    (hl : a.q.legal a.k l) (he : l.length ≤ a.i) : a.fits l.prod := by
  refine ⟨hl.pos,?_⟩
  have g := Nat.le_trans hl.upper (Nat.pow_le_pow_right
    (show 0 < a.q.limit a.k from Nat.pow_pos (by decide)) he)
  apply Nat.le_trans (Nat.mul_le_mul_left 2 g)
  rw [Chart.limit,ceiling,← Nat.pow_mul,Nat.add_mul,width,e,Nat.min_eq_right (blocks_fit hi),
    w,← Nat.add_assoc,Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_refl _

end Frame
end MSSC
