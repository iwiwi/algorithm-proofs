module

public import Convolution.Equality.Certificate
public import Convolution.Number.Iterate

@[expose] public section
set_option autoImplicit false

/-! Key conversion, coefficient tables and deterministic layouts. -/

namespace MSSC
variable {A B I J : Type} [Model A] [Model B] {n k lo : I → Nat} {d : I → SplitPlan} {x : I → A} {q : I → Chart}
    {f : I → Table} {u : I → Int}

def Known.powInt (h : Known n x u) (r : Nat) :
    Known n x (fun i => (u i)^r) := by
  induction r with
  | zero => exact (Known.int _ 1).change fun _ => by simp
  | succ r ih => exact (ih.imul h).change fun _ => by rw [Int.pow_succ]

def Loaded.keyed {W : I → Weights} (h : Loaded n x f) (hd : Configured n x d)
    (hl : Known n x lo) (hw : Known n x W) (pos : ∀ i, 0 < lo i) :
    Certified (Work n x (fun i => MSSC.keyed (d i).n (lo i) (W i) (f i)) (fun i => SplitPlan.budget (d i)))
      (ShortTable n (fun i => MSSC.keyed (d i).n (lo i) (W i) (f i))) := by
  let l i := cube (d i).n
  have hs := ShortRows.cube hd.N.poly
  have v := (h.member l).read (hs.arg x)
  have e := (v.iadd ((hw.member l).phase (hs.arg x))).imod (hl.member l).cast
    (by intro z; simpa using pos z.1)
  exact ⟨hd.cubeBase.support hs hd.baseSize (fun _ => nodup_cube _) e,.on e.small⟩

def Loaded.powerTable (h : Loaded n x f) (hd : Configured n x d) (r : Nat) :
    Certified (Work n x (fun i => MSSC.powerTable (d i).n r (f i)) (fun i => SplitPlan.budget (d i)))
      (ShortTable n (fun i => MSSC.powerTable (d i).n r (f i))) := by
  have hs := ShortRows.cube hd.N.poly
  have v := ((h.member _).read (hs.arg x)).powInt r
  exact ⟨hd.cubeBase.support hs hd.baseSize (fun _ => nodup_cube _) v,.on v.small⟩

structure Provided (n : I → Nat) (x : I → A) (q : I → Chart) where
  plan : Configured n x (fun i => (q i).plan)
  b : Param n x (fun i => (q i).b)
  X : Loaded n x (fun i => (q i).X)
  Y : Loaded n x (fun i => (q i).Y)
  Z : Loaded n x (fun i => (q i).Z)

namespace Provided

def N (h : Provided n x q) : Param n x (fun i => (q i).n) := h.plan.N

def pull (h : Provided n x q) (p : J → I) :
    Provided (fun j => n (p j)) (fun j => x (p j)) (fun j => q (p j)) :=
  ⟨h.plan.pull p,h.b.pull p,h.X.pull p,h.Y.pull p,h.Z.pull p⟩

def attach (h : Provided n x q) (v : I → B) : Provided n (fun i => (x i,v i)) q :=
  ⟨h.plan.attach _,h.b.attach _,h.X.attach _,h.Y.attach _,h.Z.attach _⟩

def member (h : Provided n x q) (l : I → List B) :
    Provided (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => q z.1) :=
  (h.pull Sigma.fst).attach _

theorem rateSize (h : Provided n x q) : Small n (fun i => SplitPlan.chartRate (q i).plan) := h.plan.rateSize

def domainBase (h : Provided n x q) (hk : Param n x k) :
    Batch n x (fun i => (q i).domain (k i)) (fun i => SplitPlan.budget (q i).plan) :=
  (h.plan.cellsBase hk.known).filter (f := fun i => eligible (q i).plan.A (q i).plan.B)
    (((ShortRows.cells h.plan.m.poly h.plan.d.poly k).arg x).eligible (h.plan.left.known.member _) (h.plan.right.known.member _))

def domain (h : Provided n x q) (hk : Param n x k) :
    Batch n x (fun i => (q i).domain (k i)) (fun i => SplitPlan.chartRate (q i).plan) :=
  (h.domainBase hk).grow (.by_le fun _ => SplitPlan.baseRate_le _)

theorem validKeys (h : Provided n x q) (k : I → Nat) :
    ShortRows n (fun i => (q i).domain (k i)) :=
  (ShortRows.cells h.plan.m.poly h.plan.d.poly k).filter (fun i => eligible (q i).plan.A (q i).plan.B)

def bound (h : Provided n x q) : Param n x (fun i => (q i).bound) :=
  h.N.add h.b

def cap (h : Provided n x q) (hk : Param n x k) :
    Param n x (fun i => (q i).cap (k i)) :=
  ⟨(hk.known.min h.plan.capacity.known).fast,hk.poly.mono fun _ => Nat.min_le_left ..⟩

def limit (h : Provided n x q) (hk : Param n x k) :
    Known n x (fun i => (q i).limit (k i)) := h.bound.ceiling (h.cap hk).span

def primes (h : Provided n x q) (hk : Param n x k) (ok : ∀ i, k i = (q i).plan.k) :
    Batch n x (fun i => (q i).primesFor (k i)) (fun i => SplitPlan.chartRate (q i).plan) :=
  (pool_work h.bound (h.cap hk).span).grow (primes_within (q := q) (k := k) h.bound.poly
    ok)

theorem primesShort (h : Provided n x q) (hk : Param n x k) :
    ShortRows n (fun i => (q i).primesFor (k i)) :=
  ((ShortRows.range (h.limit hk).small).filter (fun _ => primeTest)).filter (fun z p => decide (2^span ((q z).cap (k z)) ≤ p))

end Provided

structure Layout (n : I → Nat) (x : I → A) (a : I → Frame) where
  data : Provided n x (fun z => (a z).q)
  k : Param n x (fun z => (a z).k)
  i : Param n x (fun z => (a z).i)
  ok : ∀ z, (a z).k = (a z).q.plan.k
  many : ∀ z, (a z).i ≤ steps

namespace Layout
variable {a : I → Frame} {W : I → Weights} {L : I → Nat} {l : I → List Nat}

def pull (h : Layout n x a) (f : J → I) :
    Layout (fun z => n (f z)) (fun z => x (f z)) (fun z => a (f z)) :=
  ⟨h.data.pull f,h.k.pull f,h.i.pull f,fun z => h.ok (f z),fun z => h.many (f z)⟩

def attach (h : Layout n x a) (v : I → B) :
    Layout n (fun z => (x z,v z)) a :=
  ⟨h.data.attach _,h.k.attach _,h.i.attach _,h.ok,h.many⟩

def member (h : Layout n x a) (v : I → List B) :
    Layout (fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val)) (fun z => a z.1) :=
  (h.pull Sigma.fst).attach _

theorem valid (h : Layout n x a) : ∀ z, (a z).k ≤ (a z).d := fun z => Frame.suffix_ok (h.ok z)
def p (h : Layout n x a) : Param n x (fun z => (a z).p) := h.data.plan.p
def m (h : Layout n x a) : Param n x (fun z => (a z).m) := h.data.plan.m
def suffix (h : Layout n x a) : Param n x (fun z => (a z).d) := h.data.plan.d
def e (h : Layout n x a) : Param n x (fun z => (a z).e) :=
  let r := h.data.cap h.k
  ⟨(r.known.min (r.span.mul h.i).known).fast,h.k.poly.mono fun _ => Frame.nominal _⟩
def w (h : Layout n x a) : Param n x (fun z => (a z).w) :=
  (h.data.bound.extra.mul h.i).add (.const _ 1)
def t (h : Layout n x a) : Param n x (fun z => (a z).t) :=
  h.e.sub h.data.plan.s
def width (h : Layout n x a) : Param n x (fun z => (a z).width) := h.e.add h.w
def limit (h : Layout n x a) : Known n x (fun z => (a z).q.limit (a z).k) :=
  h.data.limit h.k
theorem baseSize (h : Layout n x a) : Small n (fun z => SplitPlan.budget (a z).q.plan) :=
  h.data.plan.baseSize
theorem midSize (h : Layout n x a) : Small n (fun z => SplitPlan.middle (a z).q.plan) :=
  h.data.plan.midSize
def cells (h : Layout n x a) :
    Batch n x (fun z => (a z).domain) (fun z => SplitPlan.budget (a z).q.plan) :=
  h.data.plan.cellsBase h.k.known

def code (h : Layout n x a) :
    Work n x (fun z => (a z).code) (fun z => SplitPlan.budget (a z).q.plan) := by
  apply (matrix_work h.m h.t).budget
  apply Within.by_le
  intro z
  have ht : (a z).t ≤ (a z).d :=
    Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (a z).nominal (h.valid z))
  apply Nat.le_trans _ (a z).q.plan.front_le
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) ht)

theorem shortWeights (h : Layout n x a) (hl : ∀ z, (a z).q.legal (a z).k (l z))
    (he : ∀ z, (l z).length ≤ (a z).i) :
    Small n (fun z => (a z).weigh (l z)) := by
  apply Small.list (by simpa only [Frame.weigh_length] using h.m.poly)
  have hs := (h.i.poly.mono he).small.mul
    ((h.limit.small.pow h.i.poly).mul (h.limit.small.pow h.m.poly))
  exact (hs.reindex Sigma.fst).le fun z =>
    Frame.weigh_size (hl z.1) (he z.1) _ z.2.property

theorem denseFactor (h : Layout n x a) :
    Poly n (fun z => 1+((a z).m+2)*2^(a z).w) := by
  have he : Poly n (fun z => 2^(a z).w) := by
    exact h.data.bound.poly.wide h.many
  exact (Poly.const 1).add ((h.m.poly.add (.const 2)).mul he)

theorem dense (h : Layout n x a) (L : I → Nat) (W : I → Weights) (r t : Nat) (off : I → Int) :
    Within n (fun z => ((a z).probe (L z) (W z) r t (off z)).denseBill (a z).code)
      (fun z => SplitPlan.budget (a z).q.plan) := by
  apply ((Within.refl _ _).factor h.denseFactor).mono
  intro z
  rw [Nat.mul_comm]
  exact (a z).dense_bound (h.ok z) ..

theorem full (h : Layout n x a) (hl : ∀ z, (a z).q.legal (a z).k (l z))
    (he : ∀ z, (l z).length = (a z).i) (r t : Nat) {off : I → Int}
    (hf : ∀ z, off z = 0 ∨ off z = -((l z).prod:Int)) :
    Within n (fun z => ((a z).probe (l z).prod ((a z).weigh (l z)) r t (off z)).bill
      (a z).code) (fun z => SplitPlan.budget (a z).q.plan) := by
  have m := h.m.poly.add (.const 1)
  have hc := h.denseFactor.add (((Poly.const 5).add ((Poly.const 3).mul m)).add
    (m.mul (h.m.poly.bounded_pow h.many)))
  apply ((Within.refl _ _).factor hc).mono
  intro z
  rw [Nat.mul_comm]
  exact Frame.bill_bound (h.ok z) (h.many z) (hl z) (he z) _ _ (hf z)

end Layout
end MSSC
