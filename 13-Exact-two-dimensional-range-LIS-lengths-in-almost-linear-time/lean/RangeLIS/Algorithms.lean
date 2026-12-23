module

public import RangeLIS.Shelves

@[expose] public section

/-!
Recursive cuts, choices of parameters, and source executions for the batch and the index.
-/

/-!
A complete binary tree of padded index intervals. The chosen boundary
is the midpoint, rounded up for a singleton. All three window endpoints
are clamped at the actual input length.
-/

namespace RangeLIS
open Code

def rack (H : Nat) (k : Gear) (n : Nat) (F : V) := V.pair (context H n F) (.pair (.num k.inner) (.num k.span))

def divideArgs (H : Nat) (k : Gear) (n : Nat) (F : V) (s h : Nat) :=
  V.pair (rack H k n F) (.pair (.num s) (.num (width h)))

def center (s h : Nat) := s + (width h - width h / 2)

def pivot (n s h : Nat) := min (center s h) n

def sideData (H : Nat) (k : Gear) (A : List Nat) (F : V) (s h : Nat) :=
  cutData H k A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length)

def midpoint (t : Code) :=
  let w := t.R.R
  t.R.L.plus (w.minus (w.quot (lit 2)))

def midCode (t : Code) := (midpoint t).minimum t.L.L.L.R

def prepareSide : Code :=
  let sh := arg.L.L.L.L
  let n := arg.L.L.L.R
  let F := arg.L.L.R
  let N := sh.R.L
  let s := arg.R.L
  let w := arg.R.R
  let X := midCode arg
  let left := (sh.fork (N.fork ((lit 0).fork F))).fork ((s.minimum n).fork X)
  let rev := (sh.fork (N.fork (n.fork F))).fork
    ((n.minus ((s.plus w).minimum n)).fork (n.minus X))
  (arg.L.R.R.fork (N.fork (arg.L.R.L.fork rev))).fork left

def divideLeft (t : Code) := t.L.fork (t.R.L.fork (t.R.R.quot (lit 2)))
def divideRight (t : Code) := t.L.fork ((midpoint t).fork (t.R.R.quot (lit 2)))

def initBody : Code :=
  let next := ((divideLeft arg).seq .again).fork ((divideRight arg).seq .again)
  let branch := Code.test (arg.R.R.quot (lit 2)) next (lit 0)
  (((prepareSide.seq primeCode).fork branch).seq (lit 0))

def initCode := Code.fn initBody

variable {b : Budget} {p q : Code} {k : Gear} {H n s h : Nat} {A : List Nat} {F z : V}

theorem center_eq (s h : Nat) : center s (h+1) = s+width h := by
  rw [center,width_half,width_next]; omega

theorem center_bound (s h : Nat) : s ≤ center s h ∧ center s h ≤ s+width h := by
  unfold center
  omega

theorem Source.two (src : Source b.cap H k A F) : 2 ≤ b.cap := by
  have := src.capacity
  have := width_pos H
  omega

theorem Source.room (src : Source b.cap H k A F) : width H ≤ b.cap := by
  have := src.capacity
  omega

theorem Work.midpoint (w : Wire b p q z (divideArgs H k n F s h)) (hp : 2 ≤ b.cap)
    (cap : s+width h ≤ b.cap) :
    Wire b p (midpoint q) z (.num (center s h)) :=
  w.R.L.plus (w.R.R.minus (w.R.R.quot (Work.lit hp))) (Nat.le_trans (center_bound ..).2 cap)

theorem Work.midCode (w : Wire b p q z (divideArgs H k n F s h)) (hp : 2 ≤ b.cap)
    (cap : s+width h ≤ b.cap) :
    Wire b p (midCode q) z (.num (pivot n s h)) :=
  (w.midpoint hp cap).minimum w.L.L.L.R

theorem side_work (src : Source b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    Wire b p prepareSide (divideArgs H k A.length F s h) (sideData H k A F s h) := by
  have w := Work.same b p (divideArgs H k A.length F s h)
  have sh := w.L.L.L.L
  have n := w.L.L.L.R
  have F' := w.L.L.R
  have N := sh.R.L
  have cap := Nat.le_trans top (src.room (b := b))
  have mid := w.midCode (src.two (b := b)) cap
  have left := (sh.fork (N.fork (Work.zero.fork F'))).fork ((w.R.L.minimum n).fork mid)
  have rev := (sh.fork (N.fork (n.fork F'))).fork
    ((n.minus ((w.R.L.plus w.R.R cap).minimum n)).fork (n.minus mid))
  exact (w.L.R.R.fork (N.fork (w.L.R.L.fork rev))).fork left

theorem Work.half (w : Wire b p q z (divideArgs H k n F s (h+1))) (hp : 2 ≤ b.cap) :
    Wire b p (q.R.R.quot (Code.lit 2)) z (.num (width h)) :=
  (w.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))

theorem Work.subtrees (w : Wire b p q z (divideArgs H k n F s (h+1))) (hp : 2 ≤ b.cap)
    (cap : s+width (h+1) ≤ b.cap) :
    Wire b p (divideLeft q) z (divideArgs H k n F s h) ∧
    Wire b p (divideRight q) z (divideArgs H k n F (s+width h) h) := by
  have half := w.half hp
  have mid := (w.midpoint hp cap).out (congrArg V.num (center_eq s h))
  exact ⟨w.L.fork (w.R.L.fork half),w.L.fork (mid.fork half)⟩

end RangeLIS

/-! Preprocess all cuts from the root to the singleton intervals. The
sum of their padded lengths is exactly the padded length per level. -/

namespace RangeLIS
open Code

def sectionCost (H : Nat) (k : Gear) :=
  histUnit H + histUnit H + histUnit H * (tableSteps H k.inner + 1) + ((H+1)*fanCost H k.inner k.span + (H+2))

def perIndex (H : Nat) (k : Gear) := 2*sectionCost H k+2

def forestCost (H : Nat) (k : Gear) (h : Nat) := (h+1)*(width h*perIndex H k)

theorem prime_level (H : Nat) (k : Gear) (h : Nat) : primeCost H k (width h)+1 ≤ width h*perIndex H k := by
  have w := width_pos h
  have eq : primeCost H k (width h)+1 = (width h+1)*sectionCost H k+2 := by
    unfold primeCost histCost sectionCost suffixVisitCost
    rw [Nat.mul_add (width h+1) _ ((H+1)*fanCost H k.inner k.span + (H+2)),Nat.mul_add (width h+1) _ (histUnit H * _),
      Nat.mul_add (width h+1) (histUnit H) (histUnit H),←Nat.mul_assoc (width h+1)]
    omega
  rw [eq,perIndex,Nat.mul_add,←Nat.mul_assoc]
  have := Nat.mul_le_mul_right (sectionCost H k) (show width h+1 ≤ width h*2 by omega)
  omega

theorem forest_next (H : Nat) (k : Gear) (h : Nat) :
    primeCost H k (width (h+1)) + (forestCost H k h + forestCost H k h) + 1 ≤
      forestCost H k (h+1) := by
  have := prime_level H k (h+1)
  have eq : width (h+1)*perIndex H k = width h*perIndex H k + width h*perIndex H k := by
    rw [width_next,Nat.add_mul]
  unfold forestCost
  rw [Nat.succ_mul (h+1),eq,Nat.mul_add]
  omega

variable {b : Budget} {k : Gear} {H s h : Nat} {A : List Nat} {F : V} {p : Code}

theorem Source.side (src : Source b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    Work b p (prepareSide.seq primeCode) (divideArgs H k A.length F s h)
      (.num 0) (primeCost H k (width h)) := by
  have both := center_bound s h
  apply (side_work (b := b) src top p).use
  unfold sideData pivot
  exact src.prep (by omega) (by omega) (by omega) (by omega) (by omega) p

theorem init_work (src : Source b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    Work b p initCode (divideArgs H k A.length F s h) (.num 0) (forestCost H k h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b initBody (divideArgs H k A.length F s 0)
    have z : Wire b initBody (arg.R.R.quot (lit 2)) (divideArgs H k A.length F s 0)
        (.num 0) := w.R.R.quot (Work.lit two)
    have f := src.side (b := b) top initBody
    refine Work.weaken (Work.enter ((f.fork (z.iszero Work.zero)).seq Work.zero)) ?_
    rw [forestCost,Nat.one_mul]
    exact prime_level ..
  | succ h ih =>
    have w := Work.same b initBody (divideArgs H k A.length F s (h+1))
    obtain ⟨l,r⟩ := w.subtrees two (Nat.le_trans top (src.room (b := b)))
    have wh := width_next h
    have left := l.use (ih (by omega)).again
    have right := r.use (ih (by omega)).again
    have pos := Nat.ne_of_gt (width_pos h)
    have f := src.side (b := b) top initBody
    refine Work.weaken (Work.enter ?_) (forest_next ..)
    exact (f.fork ((w.half two).nz pos (left.fork right))).seq Work.zero

theorem primed_here (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (run : Cached b p initCode (divideArgs H k A.length F s h)) :
    Primed b H k A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length) := by
  have call := run.body.before.fork.1.after (side_work src top initBody)
  have both := center_bound s h
  apply src.primed _ _ _ call <;> first | omega | (unfold pivot; omega)

theorem primed_children (src : Source b.cap H k A F) (top : s+width (h+1) ≤ width H)
    (run : Cached b p initCode (divideArgs H k A.length F s (h+1))) :
    Cached b arg initCode (divideArgs H k A.length F s h) ∧
    Cached b arg initCode (divideArgs H k A.length F (s+width h) h) := by
  have two := src.two (b := b)
  have w := Work.same b initBody (divideArgs H k A.length F s (h+1))
  obtain ⟨l,r⟩ := w.subtrees two (Nat.le_trans top (src.room (b := b)))
  have branch := (run.body.before.fork.2.yes (w.half two) (Nat.ne_of_gt (width_pos h))).fork
  exact ⟨(branch.1.after l).unroll,(branch.2.after r).unroll⟩

end RangeLIS

/-! Locate a cut strictly after the left index floor and no later than
the right endpoint. The singleton case also has this form. -/

namespace RangeLIS
open Code

def directAsk := ((arg.L.seq prepareSide).fork arg.R).seq boxCode

def locateBody : Code :=
  let X := midCode arg.L
  let left := ((divideLeft arg.L).fork arg.R).seq .again
  let right := ((divideRight arg.L).fork arg.R).seq .again
  .test (arg.R.L.L.less X) (.test (arg.R.L.R.less X) left directAsk) right

def locateCode := Code.fn locateBody
def locateSteps (H : Nat) (k : Gear) (h : Nat) := boxCost H k + (h+1)

variable {b : Budget} {k : Gear} {H s h l r a c : Nat} {A : List Nat} {F : V} {p : Code}

theorem direct_ask (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (hot : Cached b arg initCode (divideArgs H k A.length F s h))
    (lo : s ≤ l) (hi : r ≤ s+width h) (rr : r ≤ A.length)
    (lx : l < pivot A.length s h) (xr : pivot A.length s h ≤ r)
    (ac : a < c) (high : c ≤ width H) (p : Code) :
    Work b p directAsk (.pair (divideArgs H k A.length F s h) (bounds l r a c))
      (.num (box A l r a c)) (boxCost H k) := by
  have primed := primed_here src top hot
  have a' := Work.same b p (.pair (divideArgs H k A.length F s h) (bounds l r a c))
  have q := at_cut_bound src primed (by omega) lx xr (by omega) (by omega) ac high p
  exact ((a'.L.use (side_work src top p)).fork a'.R).use q

theorem locate_work (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (hot : Cached b arg initCode (divideArgs H k A.length F s h))
    (lo : s ≤ l) (hi : r ≤ s+width h) (lr : l < r) (rr : r ≤ A.length)
    (ac : a < c) (high : c ≤ width H) (p : Code) :
    Work b p locateCode (.pair (divideArgs H k A.length F s h) (bounds l r a c))
      (.num (box A l r a c)) (locateSteps H k h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b locateBody (.pair (divideArgs H k A.length F s 0) (bounds l r a c))
    have m := w.left.midCode two (Nat.le_trans top (src.room (b := b)))
    have eq : pivot A.length s 0 = r := by
      unfold pivot center
      rw [width_zero] at hi ⊢
      omega
    have lx : l < pivot A.length s 0 := by omega
    have xr : pivot A.length s 0 ≤ r := by omega
    exact Work.enter (w.R.L.L.lt m lx (w.R.L.R.ge m xr
      (direct_ask src top hot lo hi rr lx xr ac high _)))
  | succ h ih =>
    have w := Work.same b locateBody (.pair (divideArgs H k A.length F s (h+1)) (bounds l r a c))
    have cap := Nat.le_trans top (src.room (b := b))
    have m := w.left.midCode two cap
    obtain ⟨left,right⟩ := w.left.subtrees two cap
    obtain ⟨u,v⟩ := primed_children src top hot
    have eq : pivot A.length s (h+1) = min (s+width h) A.length := by rw [pivot,center_eq]
    have wh := width_next h
    apply Work.enter
    by_cases lt : l < pivot A.length s (h+1)
    · apply w.R.L.L.lt m lt
      by_cases low : r < pivot A.length s (h+1)
      · exact w.R.L.R.lt m low ((left.fork w.R).use (ih (by omega) u lo (by omega)).again)
      · have high' := Nat.le_of_not_lt low
        exact w.R.L.R.ge m high'
          ((direct_ask src top hot lo hi rr lt high' ac high _).weaken (Nat.le_add_right _ _))
    · exact w.R.L.L.ge m (Nat.le_of_not_lt lt)
        ((right.fork w.R).use (ih (by omega) v (by omega) (by omega)).again)

end RangeLIS

/-! The padded length is the first power of two strictly greater than
n+1. The same routine computes a logarithm of the height. -/

namespace RangeLIS
open Code

def heightV (d : Nat) := V.pair (.num d) (.num (width d))

def doubleBody : Code :=
  let h := arg.R.L
  let w := arg.R.R
  let step := (h.plus (lit 1)).fork (w.plus w)
  .test (arg.L.less w) arg.R ((arg.L.fork step).seq .again)

def dimensionCode :=
  ((arg.plus (lit 1)).fork ((lit 0).fork (lit 1))).seq (.fn doubleBody)

theorem log_positive (n : Nat) : 0 < logN n := by unfold logN; omega

theorem log_cover (n : Nat) : n+1 < width (logN n) := by
  rw [width,logN,Nat.add_comm 1]
  exact Nat.lt_log2_self

theorem log_small (n : Nat) : width (logN n) ≤ 2*(n+1) := by
  rw [logN,Nat.add_comm 1,width_next]
  have : width (n+1).log2 ≤ n+1 := Nat.log2_self_le (by omega)
  omega

theorem log_below (n : Nat) : logN n ≤ n+1 := by
  have p := Nat.lt_two_pow_self (n := n+1)
  have a := (Nat.log2_lt (by omega : n+1 ≠ 0)).mpr p
  unfold logN
  omega

theorem square_fit (h : Nat) : (h+1)*(h+1) ≤ 4*width h := by
  match h with
  | 0 => decide
  | 1 => decide
  | d+2 =>
    induction d with
    | zero => decide
    | succ d ih =>
      rw [width_next (d+2)]
      have a := Nat.mul_le_mul_right (d+2+1) (by omega : 3 ≤ d+2+1)
      change (d+2+1+1)*(d+2+1+1) ≤ _
      rw [Nat.add_mul (d+2+1) 1, Nat.mul_add (d+2+1) (d+2+1) 1]
      omega

variable {b : Budget} {n : Nat}

theorem double_work {h : Nat} (cap : 2*(n+1) ≤ b.cap) (le : h ≤ logN n) (p : Code) :
    Work b p (.fn doubleBody) (.pair (.num (n+1)) (heightV h))
      (heightV (logN n)) (logN n-h+1) := by
  have x := Work.same b doubleBody (.pair (.num (n+1)) (heightV h))
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have lo : width h ≤ n+1 := by
      have a : h ≤ (n+1).log2 := by unfold logN at lt; omega
      exact Nat.le_trans (width_mono a) (Nat.log2_self_le (by omega))
    have hi : width h+width h ≤ b.cap := by omega
    have inc : h+1 ≤ b.cap := by have := log_below n; omega
    have next := (x.R.L.plus (Work.lit (by omega : 1 ≤ b.cap)) inc).fork
      ((x.R.R.plus x.R.R hi).out (congrArg V.num (width_next h).symm))
    have run := double_work cap (show h+1 ≤ logN n from lt) p
    exact Work.weaken (Work.enter (x.L.ge x.R.R lo ((x.L.fork next).use run.again))) (by omega)
  · subst h
    rw [Nat.sub_self]
    exact Work.enter (x.L.lt x.R.R (log_cover n) x.R)
termination_by logN n - h

theorem dimension_work (cap : 2*(n+1) ≤ b.cap) (p : Code) :
    Work b p dimensionCode (.num n) (heightV (logN n)) (logN n+1) := by
  have a := Work.same b p (.num n)
  have one : 1 ≤ b.cap := by omega
  have u := a.plus (Work.lit one) (by omega : n+1 ≤ b.cap)
  exact (u.fork (Work.zero.fork (Work.lit one))).use (double_work cap (Nat.zero_le _) p)

end RangeLIS

/-!
Select a cap m on the number of search groups. Taking
k = floor(H/m) + floor(m/2) + 1 guarantees that the sum of
the first m descending group lengths is at least H, or the
groups have already covered all heights before reaching m.
-/

namespace RangeLIS
open Code

/-- The first two schedules grow with the input size.
The last imposes a fixed cap of 2^(r+2) levels. -/
inductive Schedule
  | regular
  | star
  | limited (r : Nat)

/-- Schedules used for uniform near-linear preprocessing. -/
def Schedule.grows (s : Schedule) := ∀ r, s ≠ .limited r

/-- Apply logN until reaching at most three or using up the fuel. -/
def starLoop : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, h => if h < 4 then 0 else starLoop k (logN h) + 1

/-- Count the iterations of logN needed to reach at most three. -/
def logStar (h : Nat) := starLoop h h

/-- Limit the number of search groups with a second log or a slower schedule. -/
def wideLimit (s : Schedule) (H : Nat) :=
  let J := logN (logN H)
  match s with
  | .regular => J
  | .limited r => min J (2^(r+2))
  | .star => min J (max 4 (logN (logStar H)/5))

/-- Choices of construction and query parameters. -/
inductive Setting
  | batch
  | middle
  | quick
  | wide (s : Schedule)

/-- Settings used for uniform near-linear preprocessing. -/
def Setting.grows (m : Setting) := ∀ r, m ≠ .wide (.limited r)

def target (mode : Setting) (H : Nat) :=
  match mode with
  | .batch => (2*H).sqrt + 1
  | .middle => H.sqrt + 1
  | .quick => logN H
  | .wide s => wideLimit s H

def initialSize (H m : Nat) := H/m + m/2 + 1

def fanWidth (mode : Setting) (u : Nat) :=
  match mode with
  | .wide _ => u/2 + 1
  | _ => 1

def knob (mode : Setting) (H : Nat) : Gear :=
  let u := initialSize H (target mode H)
  ⟨u,fanWidth mode u⟩

variable {H m n k : Nat}

theorem room_quadratic (p : 0 < m) :
    2*H ≤ m*(2*initialSize H m + 1 - m) := by
  have a := Nat.lt_mul_div_succ H p
  have b := Nat.mul_le_mul_left m
    (show 2*(H/m+1) ≤ 2*initialSize H m + 1 - m by unfold initialSize; omega)
  rw [show m*(2*(H/m+1)) = 2*(m*(H/m+1)) by ac_rfl] at b
  omega

theorem max_room (k m : Nat) : m*(2*k+1-m) ≤ k*(k+1) := by
  by_cases large : 2*k+1 < m
  · rw [show 2*k+1-m=0 by omega,Nat.mul_zero]; exact Nat.zero_le _
  rcases Nat.le_total m k with e|e
  · rw [show 2*k+1-m = (k+1)+(k-m) by omega,Nat.mul_add m]
    have b := Nat.mul_le_mul_right (k-m) (by omega : m ≤ k+1)
    have := Nat.mul_le_mul_right (k+1) e
    rw [Nat.mul_comm (k+1) (k-m),Nat.sub_mul] at b
    omega
  · let u := 2*k+1-m
    have small : u ≤ k+1 := by unfold u; omega
    have a : m = k+(k+1-u) := by unfold u; omega
    change m*u ≤ _
    by_cases eq : u = k+1
    · rw [eq,show m = k by omega]
      exact Nat.le_refl _
    have b := Nat.mul_le_mul_left (k+1-u) (by omega : u ≤ k)
    have := Nat.mul_le_mul_right k small
    rw [a,Nat.add_mul k,Nat.mul_comm k u,Nat.mul_comm k (k+1)]
    rw [Nat.sub_mul (k+1) u k] at b
    omega

theorem root_limited (cap : n ≤ 2*H) : n.sqrt ≤ H := by
  have small := Nat.sqrt_le n
  by_cases b : n.sqrt < 2
  · by_cases g : H = 0
    · have := show n = 0 by omega
      subst n
      rw [g]; decide
    omega
  have := Nat.mul_le_mul_right n.sqrt (Nat.le_of_not_lt b)
  omega

theorem log_two (pos : 0 < n) : 2 ≤ logN n := by
  have c := log_cover n
  have p := log_positive n
  by_cases e : logN n = 1
  · rw [e,show width 1 = 2 by decide] at c
    omega
  omega

theorem log_shrink (lo : 2 ≤ n) : logN n ≤ n := by
  have a : n+1 < width n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    induction k with
    | zero => decide
    | succ k ih =>
      rw [← Nat.add_assoc 2 k 1, width_next]; omega
  have b := (Nat.log2_lt (by omega : n+1 ≠ 0)).mpr a
  unfold logN
  omega

theorem log_half (hi : 4 ≤ H) : 2*logN H ≤ H+2 := by
  have a : width (H+1).log2 ≤ H+1 := Nat.log2_self_le (by omega)
  by_cases p : 3 ≤ (H+1).log2
  · have big : ∀ k : Nat, 3 ≤ k → 2*k+1 ≤ width k := by
      intro k h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      induction i with
      | zero => decide
      | succ i ih =>
        rw [← Nat.add_assoc 3 i 1, width_next]
        omega
    have := big _ p
    unfold logN
    omega
  · unfold logN
    omega

theorem star_fuel {H i j : Nat} (a : H ≤ i) (b : H ≤ j) :
    starLoop i H = starLoop j H := by
  cases H with
  | zero => cases i <;> cases j <;> simp [starLoop]
  | succ H =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [starLoop]
    split
    · rfl
    · have := log_half (by omega : 4 ≤ H+1)
      rw [star_fuel (H := logN (H+1)) (i := i) (j := j) (by omega) (by omega)]
termination_by H

theorem star_low (a : H < 4) : logStar H = 0 := by
  unfold logStar
  cases H <;> simp [starLoop,a]

theorem star_high (a : 4 ≤ H) : logStar H = logStar (logN H)+1 := by
  have := log_half a
  rw [logStar,star_fuel (Nat.le_refl H) (Nat.le_succ H),starLoop,ite_eq_right (by omega)]
  rw [star_fuel (H := logN H) (i := H) (j := logN H) (by omega) (Nat.le_refl _)]
  rfl

theorem star_small (H : Nat) : logStar H ≤ H := by
  by_cases a : H < 4
  · rw [star_low a]; omega
  have := log_half (by omega : 4 ≤ H)
  rw [star_high (by omega)]
  have := star_small (logN H)
  omega
termination_by H

theorem wideLower (s : Schedule) (H : Nat) :
    min (logN (logN H)) 4 ≤ wideLimit s H := by
  cases s with
  | limited r =>
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r+2)
    simp only [wideLimit]; omega
  | _ => simp only [wideLimit]; omega

theorem wideUpper (s : Schedule) (H : Nat) : wideLimit s H ≤ logN (logN H) := by
  cases s <;> simp only [wideLimit] <;> omega

theorem wideTwo (s : Schedule) (H : Nat) : 2 ≤ wideLimit s H := by
  have := wideLower s H
  have := log_two (log_positive H)
  omega

theorem target_range (mode : Setting) (pos : 0 < H) :
    2 ≤ target mode H ∧ target mode H ≤ H+1 := by
  cases mode
  · have := root_limited (Nat.le_refl (2*H))
    have u := Nat.lt_succ_sqrt (2*H)
    by_cases e : (2*H).sqrt = 0
    · rw [e] at u
      omega
    simp only [target]
    omega
  · have := root_limited (by omega : H ≤ 2*H)
    have u := Nat.lt_succ_sqrt H
    by_cases e : H.sqrt = 0
    · rw [e] at u
      omega
    simp only [target]
    omega
  · exact ⟨log_two pos,log_below _⟩
  · rename_i s
    exact ⟨wideTwo s H,Nat.le_trans (wideUpper s H) (Nat.le_trans (log_shrink (log_two pos)) (log_below H))⟩

theorem initial_valid (lo : 2 ≤ m) (hi : m ≤ H+1) : GroupSize H (initialSize H m) := by
  refine ⟨Nat.succ_pos _,?_,Nat.le_trans (room_quadratic (by omega)) (max_room ..)⟩
  have a : H/m ≤ H/2 := Nat.div_le_div_left lo (by decide)
  unfold initialSize
  omega

theorem knob_valid (mode : Setting) (pos : 0 < H) : GroupSize H (knob mode H).inner :=
  initial_valid (target_range mode pos).1 (target_range mode pos).2

theorem knob_jump (mode : Setting) (H : Nat) : 0 < (knob mode H).span := by
  cases mode <;> exact Nat.succ_pos _

theorem knob_levels (mode : Setting) (pos : 0 < H) :
    level (knob mode H).inner H + 1 ≤ target mode H := by
  have t := (target_range mode pos).1
  exact level_bound (by omega) (room_quadratic (by omega))

end RangeLIS

namespace RangeLIS
open Code

def rootBody : Code :=
  let i := arg.R
  .test (arg.L.less (i.times i)) i ((arg.L.fork (i.plus (lit 1))).seq .again)

def starBody : Code :=
  .test (arg.less (lit 4)) (lit 0)
    ((dimensionCode.L.seq .again).keep (arg.L.plus (lit 1)))

/-- Compute min(J,2^r) with only small literals. -/
def clipper : Nat → Code
  | 0 => arg.minus (arg.minus (lit 1))
  | r+1 => arg.minus (arg.minus ((lit 2).times (clipper r)))

theorem clipper_work (r J : Nat) (le : 2*(J+1) ≤ b.cap) (p : Code) :
    Work b p (clipper r) (.num J) (.num (min J (2^r))) 0 := by
  have e := Work.same b p (.num J)
  induction r with
  | zero =>
    exact (e.minus (e.minus (Work.lit (by omega : 1 ≤ b.cap)))).out
      (congrArg V.num (by rw [Nat.pow_zero]; omega))
  | succ r ih =>
    have v := (Work.lit (by omega : 2 ≤ b.cap)).times ih (by omega)
    exact (e.minus (e.minus v)).out (congrArg V.num (by rw [Nat.pow_succ]; omega))

def wideCode (s : Schedule) :=
  let j := dimensionCode.L.seq dimensionCode.L
  match s with
  | .regular => j
  | .limited r => j.seq (clipper (r+2))
  | .star =>
    let rank := (.fn starBody : Code).seq dimensionCode.L
    (j.fork rank).seq (arg.L.minus (arg.L.minus ((lit 4).larger (arg.R.quot (lit 5)))))

def targetCode (mode : Setting) :=
  match mode with
  | .batch => ((arg.plus arg).fork (lit 1)).seq (.fn rootBody)
  | .middle => (arg.fork (lit 1)).seq (.fn rootBody)
  | .quick => dimensionCode.L
  | .wide s => wideCode s

def tuneCode (mode : Setting) :=
  let u := ((arg.R.quot arg.L).plus (arg.L.quot (lit 2))).plus (lit 1)
  (targetCode mode).keep (u.fork (match mode with | .wide _ => (u.quot (lit 2)).plus (lit 1) | _ => lit 1))

def tuneCost (H : Nat) := 10*(H+1)

variable {H n : Nat} {b : Budget}

theorem root_work {i : Nat} (cap : (H+1)*(H+1) ≤ b.cap) (size : n ≤ 2*H)
    (lim : i ≤ Nat.sqrt n+1) (p : Code) :
    Work b p (.fn rootBody) (.pair (.num n) (.num i))
      (.num (Nat.sqrt n+1)) (H+1-i+1) := by
  have e := Work.same b rootBody (.pair (.num n) (.num i))
  have hi : Nat.sqrt n+1 ≤ H+1 := Nat.succ_le_succ (root_limited size)
  have maxL := Nat.le_trans (Nat.le_mul_of_pos_right (H+1) (Nat.succ_pos H)) cap
  have sq := e.R.times e.R (Nat.le_trans (Nat.mul_le_mul
    (Nat.le_trans lim hi) (Nat.le_trans lim hi)) cap)
  rcases Nat.lt_or_eq_of_le lim with lt|eq
  · have le := Nat.le_of_lt_succ lt
    have cmp := Nat.le_trans (Nat.mul_le_mul le le) (Nat.sqrt_le n)
    have step := root_work cap size lt p
    have next := e.R.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega : i+1 ≤ b.cap)
    exact Work.weaken (Work.enter (e.L.ge sq cmp ((e.L.fork next).use step.again))) (by omega)
  · subst i
    exact Work.weaken (Work.enter (e.L.lt sq (Nat.lt_succ_sqrt n) e.R)) (by omega)
termination_by H+1-i

theorem star_work {H : Nat} (size : 2*(H+1) ≤ b.cap) (four : 4 ≤ b.cap) (p : Code) :
    Work b p (.fn starBody) (.num H) (.num (logStar H)) (7*H+1) := by
  have e := Work.same b starBody (.num H)
  refine Work.weaken (Work.enter (t := 7*H) ?_) (Nat.le_refl _)
  by_cases lo : H < 4
  · rw [star_low lo]
    exact (e.lt (Work.lit four) lo Work.zero).weaken (Nat.zero_le _)
  · have := log_half (by omega : 4 ≤ H)
    have bound := star_small (logN H)
    have next := star_work (H := logN H) (by omega) four p
    have h := Work.same b starBody (.pair (.num (logStar (logN H))) (.num H))
    have out := h.L.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega)
    have z := ((dimension_work size starBody).L.seq next.again).keep out
    rw [star_high (by omega)]
    exact e.ge (Work.lit four) (by omega) (z.weaken (by omega))
termination_by H

theorem wide_work (s : Schedule) (pos : 0 < H) (cap : (H+1)*(H+1)+2 ≤ b.cap) (p : Code) :
    Work b p (wideCode s) (.num H) (.num (wideLimit s H)) (tuneCost H) := by
  have := Nat.mul_le_mul_right (H+1) (show 2 ≤ H+1 by omega)
  have size : 2*(H+1) ≤ b.cap := by omega
  have a := log_below H
  have c := log_shrink (log_two pos)
  have j := (dimension_work size p).L.seq
    (dimension_work (by omega : 2*(logN H+1) ≤ b.cap) p).L
  cases s with
  | limited r =>
    have z := clipper_work (b := b) (r+2) (logN (logN H)) (by omega) p
    exact (j.seq z).weaken (by unfold tuneCost; omega)
  | regular => exact j.weaken (by unfold tuneCost; omega)
  | star =>
    have t := star_small H
    have d := log_below (logStar H)
    have z := (star_work size (by omega) p).seq
      (dimension_work (by omega : 2*(logStar H+1) ≤ b.cap) p).L
    have e := Work.same b p (.pair (.num (logN (logN H))) (.num (logN (logStar H))))
    have r := (Work.lit (by omega : 4 ≤ b.cap)).larger (e.R.quot (Work.lit (by omega : 5 ≤ b.cap)))
    have v := e.L.minus (e.L.minus r)
    have eq : logN (logN H) - (logN (logN H) - max 4 (logN (logStar H)/5)) = wideLimit .star H := by
      simp only [wideLimit]
      omega
    exact ((j.fork z).seq (v.out (congrArg V.num eq))).weaken (by unfold tuneCost; omega)

theorem target_work (mode : Setting) (pos : 0 < H) (cap : (H+1)*(H+1)+2 ≤ b.cap) (p : Code) :
    Work b p (targetCode mode) (.num H) (.num (target mode H)) (tuneCost H) := by
  have small : (H+1)*(H+1) ≤ b.cap := by omega
  have two := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ H+1)) small
  have e := Work.same b p (.num H)
  have one : 1 ≤ b.cap := by omega
  have l := log_below H
  cases mode
  · have w := root_work small (Nat.le_refl (2*H)) (by omega : 1 ≤ Nat.sqrt (2*H)+1) p
    have start := (e.plus e (by omega)).out (congrArg V.num (Nat.two_mul H).symm)
    exact ((start.fork (Work.lit one)).use w).weaken (by unfold tuneCost; omega)
  · have w := root_work small (by omega : H ≤ 2*H) (by omega : 1 ≤ H.sqrt+1) p
    exact ((e.fork (Work.lit one)).use w).weaken (by unfold tuneCost; omega)
  · exact (dimension_work two p).L.weaken (by unfold tuneCost; omega)
  · exact wide_work _ pos cap p

theorem tune_work (mode : Setting) (pos : 0 < H) (cap : (H+1)*(H+1)+2 ≤ b.cap) (p : Code) :
    Work b p (tuneCode mode) (.num H) (.pair (.num (knob mode H).inner) (.num (knob mode H).span)) (tuneCost H) := by
  have small : (H+1)*(H+1) ≤ b.cap := by omega
  have two := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ H+1)) small
  have e := Work.same b p (.pair (.num (target mode H)) (.num H))
  have bound := (knob_valid mode pos).bound
  simp only [knob,initialSize] at bound
  have step := (e.R.quot e.L).plus (e.L.quot (Work.lit (by omega : 2 ≤ b.cap))) (by omega)
  have one : 1 ≤ b.cap := by omega
  have u := step.plus (Work.lit one) (by omega)
  unfold tuneCode
  refine (target_work mode pos cap p).keep (u := 0) ?_
  cases mode
  · exact u.fork (Work.lit one)
  · exact u.fork (Work.lit one)
  · exact u.fork (Work.lit one)
  · rename_i s
    have le : (H/target (.wide s) H + target (.wide s) H/2 + 1)/2+1 ≤ b.cap := by
      have : 0 < b.cap := one
      omega
    exact u.fork ((u.quot (Work.lit (by omega : 2 ≤ b.cap))).plus (Work.lit one) le)

end RangeLIS

/-! Bootstrap the two programs with the same call on the size and the
permutation. The call itself is charged to initialization. -/

namespace RangeLIS
open Code

def configCode (mode : Setting) : Code :=
  let h := arg.L.L
  let N := arg.L.R
  let n := arg.R.L
  let word := arg.R.R
  let data := ((N.fork (lit 0)).fork word).seq bufferCode
  let sh := h.fork (N.fork (h.seq zerosCode))
  let key := ((sh.fork n).fork data).fork (h.seq (tuneCode mode))
  key.fork ((lit 0).fork N)

def rootBodyCode (mode : Setting) := (arg.L.seq dimensionCode).keep (configCode mode)

def accessRoot (mode : Setting) := (arg.L.fork arg.R.L).seq (.fn (rootBodyCode mode))

def preWith (mode : Setting) := (accessRoot mode).seq initCode

def preProgram := preWith .batch

def bootSteps (H n : Nat) :=
  (H+1) + ((H+1 + bufferCost H n) + tuneCost H) + 1

def prepareSteps (H : Nat) (k : Gear) (n : Nat) := bootSteps H n + forestCost H k H

def rootArgs (n : Nat) (A : List Nat) := V.pair (.num n) (pack A)

variable {n H : Nat} {k : Gear} {A : List Nat} {Q : List Rect} {p : Code} {b : Budget}

theorem boot_steps (mode : Setting) (perm : Permutation n A) (p : Code) :
    ∃ k F, k = knob mode (logN n) ∧ Source (limit n) (logN n) k A F ∧
      Work ⟨limit n,[]⟩ p (.fn (rootBodyCode mode)) (rootArgs n A)
        (divideArgs (logN n) k A.length F 0 (logN n)) (bootSteps (logN n) n) := by
  let H := logN n
  let b : Budget := ⟨limit n,[]⟩
  have room : 2*(n+1) ≤ b.cap := by change _ ≤ 1024*(n+1); omega
  have big : width H + width H + width H + 1 ≤ b.cap := by
    have hi : width H ≤ 2*(n+1) := log_small n
    change _ ≤ 1024*(n+1)
    omega
  have hp : width H + 1 ≤ b.cap := by omega
  have cap : (H+1)*(H+1)+2 ≤ b.cap := by
    have hi : width H ≤ 2*(n+1) := log_small n
    have := square_fit H
    change _ ≤ 1024*(n+1)
    omega
  have fits : n ≤ width H := Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt (log_cover n))
  obtain ⟨F,idx,call⟩ := forward_work (b := b) hp (rootBodyCode mode) perm fits
  let k := knob mode H
  have choose := tune_work (b := b) mode (log_positive n) cap (rootBodyCode mode)
  have src : Source b.cap H k A F :=
    ⟨big,perm.bounded.lift fits,by rwa [perm.size],knob_valid mode (log_positive n),knob_jump ..,idx⟩
  have e := Work.same b (rootBodyCode mode) (rootArgs n A)
  have a := Work.same b (rootBodyCode mode) (.pair (heightV H) (rootArgs n A))
  have task := e.L.use (dimension_work (b := b) room (rootBodyCode mode))
  have h := a.L.L
  have N := a.L.R
  have z := h.use (zeros_work b (rootBodyCode mode) (by omega) H 0)
  have array := ((N.fork Work.zero).fork a.R.R).use call
  have sh := h.fork (N.fork z)
  have key := ((sh.fork a.R.L).fork array).fork (h.use choose)
  have data := key.fork (Work.zero.fork N)
  refine ⟨k,F,rfl,src,?_⟩
  rw [perm.size]
  exact Work.enter (task.keep (data.weaken (by unfold H; omega)))

theorem pre_work (mode : Setting) (perm : Permutation n A) (p : Code) :
    ∃ k F, k = knob mode (logN n) ∧ Source (limit n) (logN n) k A F ∧
      Work ⟨limit n,[]⟩ p (.fn (rootBodyCode mode)) (rootArgs n A)
        (divideArgs (logN n) k A.length F 0 (logN n)) (bootSteps (logN n) n) ∧
      Work ⟨limit n,[]⟩ p (preWith mode) (input n A []) (.num 0)
        (prepareSteps (logN n) k n) := by
  obtain ⟨k,F,t,src,run⟩ := boot_steps mode perm p
  have e := Work.same ⟨limit n,[]⟩ p (input n A [])
  have prep := init_work (b := ⟨limit n,[]⟩) src (by omega : 0+width (logN n) ≤ width (logN n)) p
  exact ⟨k,F,t,src,run,((e.L.fork e.R.L).use run).seq prep⟩

structure InService (mode : Setting) (b : Budget) (n H : Nat) (k : Gear) (A : List Nat) (F : V) : Prop where
  length : A.length = n
  source : Source b.cap H k A F
  boot : Wire b arg (.fn (rootBodyCode mode)) (rootArgs n A) (divideArgs H k A.length F 0 H)
  warm : Cached b arg initCode (divideArgs H k A.length F 0 H)

theorem in_service {mode : Setting} {F : V} (src : Source b.cap H k A F) (len : A.length = n)
    (exec : Work ⟨b.cap,[]⟩ p (.fn (rootBodyCode mode)) (rootArgs n A) (divideArgs H k A.length F 0 H)
      (bootSteps H n))
    (hot : Cached b p (preWith mode) (input n A [])) : InService mode b n H k A F := by
  have e := Work.same b p (input n A [])
  have root := (hot.before.after (e.L.fork e.R.L)).result exec rfl
  have done := hot.after ((e.L.fork e.R.L).use root)
  exact ⟨len,src,root.reframe,done.frame _⟩

end RangeLIS

/-! The two execution theorems. A cold batch performs exactly the
same initialization as the reusable index. A separate ask activation
gets only one more rectangle and the retained input handle. -/

namespace RangeLIS
open Code

def lenFor (A : List Nat) (q : Rect) := box A (q.l-1) q.r (q.a-1) q.b

def askWith (mode : Setting) : Code :=
  let q := arg.R.R.L
  let xs := (q.L.L.minus (lit 1)).fork q.L.R
  let ys := (q.R.L.minus (lit 1)).fork q.R.R
  ((accessRoot mode).fork (xs.fork ys)).seq locateCode

def askProgram := askWith .batch

def manyBody : Code :=
  let queries := arg.R.R
  let frame := fun tail => arg.L.fork (arg.R.L.fork tail)
  let single := (frame (queries.L.fork (lit 0))).seq askProgram
  .test queries.tag (single.fork ((frame queries.R).seq .again)) (lit 0)

def allProgram : Code :=
  let empty := arg.L.fork (arg.R.L.fork (lit 0))
  (empty.seq preProgram).keep (arg.R.seq (.fn manyBody))

def perAsk (H : Nat) (k : Gear) := locateSteps H k H
def manyCost (H : Nat) (k : Gear) (m : Nat) := m * (perAsk H k+1) + 1
def allCost (H : Nat) (k : Gear) (n m : Nat) := prepareSteps H k n + manyCost H k m

variable {b : Budget} {H n : Nat} {k : Gear} {F : V} {A : List Nat} {Q : List Rect} {q : Rect}

theorem InService.ask {mode : Setting} (h : InService mode b n H k A F) (ok : Legal n q) (p : Code) :
    Work b p (askWith mode) (input n A [q]) (.num (lenFor A q)) (perAsk H k) := by
  obtain ⟨l,lr,r,a,ac,c⟩ := ok
  have := h.length
  have := h.source.order
  have answer := locate_work h.source (by omega) h.warm (Nat.zero_le (q.l-1))
    (by omega : q.r ≤ 0+width H) (by omega) (by omega)
    (by omega : q.a-1 < q.b) (by omega) p
  have e := Work.same b p (input n A [q])
  have one : 1 ≤ b.cap := by have := h.source.capacity; omega
  have w := e.R.R.L
  have root := (e.L.fork e.R.L).use h.boot.reframe
  have x := (w.L.L.minus (Work.lit one)).fork w.L.R
  have y := (w.R.L.minus (Work.lit one)).fork w.R.R
  exact (root.fork (x.fork y)).use answer

theorem InService.many (h : InService .batch b n H k A F) (legal : ∀ q ∈ Q, Legal n q) (p : Code) :
    Work b p (.fn manyBody) (input n A Q) (pack (Q.map (lenFor A))) (manyCost H k Q.length) := by
  induction Q with
  | nil =>
    have e := Work.same b manyBody (input n A [])
    rw [List.length_nil,manyCost,Nat.zero_mul]
    exact Work.enter (e.R.R.atom Work.zero)
  | cons q Q ih =>
    have e := Work.same b manyBody (input n A (q::Q))
    have w := h.ask (legal q (List.mem_cons_self ..)) manyBody
    have y := ih (fun u hu => legal u (List.mem_cons_of_mem _ hu))
    have head := (e.L.fork (e.R.L.fork (e.R.R.L.fork Work.zero))).use w
    have tail := (e.L.fork (e.R.L.fork e.R.R.R)).use y.again
    rw [List.length_cons,manyCost,Nat.succ_mul]
    exact Work.weaken (Work.enter (e.R.R.node (head.fork tail))) (by unfold manyCost; omega)

theorem all_work (perm : Permutation n A) (leg : ∀ q ∈ Q, Legal n q) :
    ∃ k, k = knob .batch (logN n) ∧
      Work ⟨limit n,[]⟩ allProgram allProgram (input n A Q) (pack (Q.map (lenFor A)))
        (allCost (logN n) k n Q.length) := by
  obtain ⟨k,F,t,src,root,run⟩ := pre_work .batch perm allProgram
  obtain ⟨K,len,hot⟩ := run.share
  rw [List.append_nil] at hot
  let b : Budget := ⟨limit n,K⟩
  have h := in_service (b := b) src perm.size root hot.cached
  have e := Work.same b allProgram (input n A Q)
  have start := (e.L.fork (e.R.L.fork Work.zero)).use hot
  have w := Work.same b allProgram (.pair (.num 0) (input n A Q))
  have first := start.keep (w.R.use (h.many leg allProgram))
  refine ⟨k,t,?_⟩
  exact (Work.pay (b := ⟨limit n,[]⟩) K (first.change rfl (by simp [b]))).weaken
    (by unfold allCost; omega)

theorem all_execution (perm : Permutation n A) (leg : ∀ q ∈ Q, Legal n q) :
    ∃ k m t, k = knob .batch (logN n) ∧
      Run (limit n) allProgram allProgram (input n A Q) blank (pack (Q.map (lenFor A))) m t ∧
      t ≤ (allCost (logN n) k n Q.length+1)*allProgram.nodes := by
  obtain ⟨k,h,w⟩ := all_work perm leg
  obtain ⟨m,t,run,steps⟩ := w.cold
  exact ⟨k,m,t,h,run,steps⟩

theorem index_execution (mode : Setting) (perm : Permutation n A) :
    ∃ k m t, k = knob mode (logN n) ∧
      Run (limit n) (preWith mode) (preWith mode) (input n A []) blank (.num 0) m t ∧
      t ≤ (prepareSteps (logN n) k n+1)*(preWith mode).nodes ∧
      ∀ q, Legal n q → ∃ r u,
        Run (limit n) (askWith mode) (askWith mode) (input n A [q]) m (.num (lenFor A q)) r u ∧
        u ≤ (perAsk (logN n) k+1)*(askWith mode).nodes := by
  obtain ⟨k,F,t,src,root,prepare⟩ := pre_work mode perm (preWith mode)
  obtain ⟨m,r,run,steps⟩ := prepare.cold
  obtain ⟨K,_,full,w⟩ := run.filled (CompleteCache.empty _)
  have ready := in_service (b := ⟨limit n,K⟩) src perm.size root w.cached
  exact ⟨k,m,r,t,run,steps,fun q ok => full.run (ready.ask ok (askWith mode))⟩

end RangeLIS
