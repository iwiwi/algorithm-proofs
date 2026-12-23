module

public import RangeLIS.Partitions
public import RangeLIS.Books

@[expose] public section

/-!
A packet holds all the pivots in several levels of a binary search.
During preparation, try every start and end index for every object.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {F : Features α} {xs : List α} {T : Nat → Cuts α}
  {b c : Budget} {cmp p q r : Code} {v : V} {x : α} {h j i k u a z : Nat}

def median (a z : Nat) := a + (z-a+1)/2

theorem median_lt (ha : a < u) (hz : z < u) : median a z < u := by unfold median; omega

theorem median_split (lt : a < z) : a < median a z ∧ median a z ≤ z := by unfold median; omega

def midPoint (a z : Code) := a.plus (((z.minus a).plus (lit 1)).quot (lit 2))

theorem medianRun (w : Wire b p q v (.num a)) (s : Wire b p r v (.num z))
    (cap : u ≤ b.cap) (two : 2 ≤ b.cap) (ha : a < u) (hz : z < u) :
    Wire b p (midPoint q r) v (.num (median a z)) := by
  have one := Work.lit (f := p) (x := v) (show 1 ≤ b.cap by omega)
  have h1 := ((s.minus w).plus one (by omega)).quot (Work.lit two)
  exact w.plus h1 (Nat.le_trans (Nat.le_of_lt (median_lt ha hz)) cap)

def binTree (i : Nat) (l r : V) : V := .pair (.num i) (.pair l r)

def deck (R : Nat → Nat) : Nat → Nat → Nat → V
  | 0, _, _ => .num 0
  | d+1, a, z =>
    let m := median a z
    binTree (R m) (deck R d a (m-1)) (deck R d m z)

def Features.codes (F : Features α) (T : Nat → Cuts α) (x : α) (i : Nat) :=
  (F.rank T x i).1

def packetArg (F : Features α) (T : Nat → Cuts α) (x : α) (k a z : Nat) :=
  V.pair (.pair (F.table T) (F.name x)) (.pair (.num k) (.pair (.num a) (.num z)))

def packetBody (cmp : Code) :=
  let a := arg.R.R.L
  let z := arg.R.R.R
  let m := midPoint a z
  let find := ((arg.L.fork m).seq (.fn (readBody cmp))).L
  let next := arg.R.L.minus (lit 1)
  let call := fun i j => (arg.L.fork (next.fork (i.fork j))).seq .again
  let branch := find.fork ((call a (m.minus (lit 1))).fork (call m z))
  Code.test arg.R.L branch (lit 0)

def packetBill (F : Features α) (j k : Nat) := (readCost F j+2)*width k-(readCost F j+1)

theorem packetNext :
    readCost F j + (packetBill F j k + packetBill F j k) + 1 ≤ packetBill F j (k+1) := by
  unfold packetBill
  rw [width_next,Nat.mul_add]
  have t : readCost F j+2 ≤ (readCost F j+2)*width k := Nat.le_mul_of_pos_right _ (width_pos _)
  omega

theorem packetRun (f : Feasible b cmp F j) (ok : Bank F h xs T F.count)
    (x : α) (k : Nat) (ha : a < F.count) (hz : z < F.count) (p : Code) :
    Work b p (.fn (packetBody cmp)) (packetArg F T x k a z)
      (deck (F.codes T x) k a z) (packetBill F j k) := by
  induction k generalizing a z with
  | zero =>
    have e := Work.same b (packetBody cmp) (packetArg F T x 0 a z)
    exact Work.weaken (Work.enter (e.R.L.iszero Work.zero)) (by
      unfold packetBill; rw [show width 0 = 1 from rfl,Nat.mul_one]; omega)
  | succ k ih =>
    have e := Work.same b (packetBody cmp) (packetArg F T x (k+1) a z)
    have m := medianRun e.R.R.L e.R.R.R f.space f.two ha hz
    have hm := median_lt ha hz
    have find := ((e.L.fork m).use (readRun f ok x hm (packetBody cmp))).L
    have next := e.R.L.minus (Work.lit f.one)
    have left := (e.L.fork (next.fork (e.R.R.L.fork (m.minus (Work.lit f.one))))).use
      (ih ha (show median a z - 1 < F.count by omega)).again
    have right := (e.L.fork (next.fork (m.fork e.R.R.R))).use (ih hm hz).again
    exact Work.weaken (Work.enter (e.R.L.nz (Nat.succ_ne_zero _) (find.fork (left.fork right))))
      packetNext

def packJob (cmp : Code) :=
  let data := arg.L.L.L
  let depth := data.L.L.R.R
  (data.fork (depth.fork (arg.L.R.fork arg.R))).seq (.fn (packetBody cmp))

def objectPrep (cmp : Code) :=
  let n := arg.L.L.L.R
  let one := (arg.fork n).seq (eachCode (.fn (readBody cmp)))
  let grid := ((arg.fork n).fork n).seq (square (packJob cmp))
  (one.fork grid).seq (lit 0)

def objectBill (F : Features α) (j : Nat) :=
  F.count*(readCost F j+1)+1 + squareSteps F.count (packetBill F j F.depth)

def packetInput (F : Features α) (T : Nat → Cuts α) (x : α) (a z : Nat) :=
  V.pair (.pair (.pair (.pair (F.table T) (F.name x)) (.num F.count)) (.num a)) (.num z)

theorem objectRun (f : Feasible b cmp F j) (ok : Bank F h xs T F.count)
    (x : α) (p : Code) :
    Work b p (objectPrep cmp) (.pair (F.table T) (F.name x)) (.num 0) (objectBill F j) := by
  have e := Work.same b p (V.pair (F.table T) (F.name x))
  have n := e.L.L.L.R
  have run := each_work (worker := .fn (readBody cmp)) (cfg := .pair (F.table T) (F.name x))
    (m := F.count) f.one (fun i hi => ⟨_,readRun f ok x hi _⟩) p
  have grid := squareRun (p := packJob cmp) (x := .pair (F.table T) (F.name x))
    (w := F.count) (t := packetBill F j F.depth) f.one (by
      intro a ha z hz
      have g := Work.same b (eachBody (packJob cmp)) (packetInput F T x a z)
      have data := g.L.L.L
      exact ⟨_,(data.fork (data.L.L.R.R.fork (g.L.R.fork g.R))).use (packetRun f ok x F.depth ha hz _)⟩) p
  exact (((e.fork n).use run).fork (((e.fork n).fork n).use grid)).seq Work.zero

structure FastRead (b : Budget) (cmp : Code) (F : Features α) (T : Nat → Cuts α) (x : α) : Prop where
  read : ∀ i, i < F.count → ∀ p, Wire b p (.fn (readBody cmp)) (rankArg F T x i)
    (replyV (F.atKey i) x (T i))
  packet : ∀ a, a < F.count → ∀ z, z < F.count → ∀ p, Wire b p (.fn (packetBody cmp))
    (packetArg F T x F.depth a z) (deck (F.codes T x) F.depth a z)

theorem objectCached (f : Feasible b cmp F j) (ok : Bank F h xs T F.count)
    (eq : c.cap = b.cap) (hot : Cached c p (objectPrep cmp) (.pair (F.table T) (F.name x))) :
    FastRead c cmp F T x := by
  have e := Work.same c p (V.pair (F.table T) (F.name x))
  have n := e.L.L.L.R
  have one : 1 ≤ c.cap := eq.symm ▸ f.one
  obtain ⟨re,gr⟩ := hot.before.fork
  constructor
  · intro i hi q
    have a := cached_each (m := F.count) one (re.after (e.fork n)) i hi
    exact (a.result (readRun f ok x hi _) eq).reframe
  · intro a ha z hz q
    have t := squareCached (w := F.count) one (gr.after ((e.fork n).fork n)) ha hz
    have g := Work.same c (eachBody (packJob cmp)) (packetInput F T x a z)
    have data := g.L.L.L
    have found := t.after (data.fork (data.L.L.R.R.fork (g.L.R.fork g.R)))
    exact (found.result (packetRun f ok x F.depth ha hz _) eq).reframe

def readyInput (F : Features α) (T : Nat → Cuts α) (xs : List α) :=
  V.pair (F.table T) (line F.name xs)

theorem packetsRun (f : Feasible b cmp F j) (ok : Bank F h xs T F.count) (p : Code) :
    Work b p (warm (objectPrep cmp)) (readyInput F T xs) (.num 0)
      (xs.length*(objectBill F j+1)+1) :=
  warmRun (e := F.name) (xs := xs) (v := F.table T) (fun x _ => ⟨_,objectRun f ok x _⟩) p

theorem packetsCached (f : Feasible b cmp F j) (ok : Bank F h xs T F.count) (eq : c.cap = b.cap)
    (hot : Cached c p (warm (objectPrep cmp)) (readyInput F T xs)) (hx : x ∈ xs) :
    FastRead c cmp F T x :=
  objectCached f ok eq (warmCached (e := F.name) hot hx)

end RangeLIS.Blocks

/-!
One reversal in coordinate order makes two integer moments injective.
The codes may have arbitrarily long runs of ties.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def total (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total v n + v n

def moment (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => moment v n + (2*n+1)*v n

variable {n p i M : Nat} {v w : Nat → Nat}

def RankRise (v w : Nat → Nat) (n : Nat) :=
  ∀ i j, i < j → j < n → v i < w i → v j ≤ w j

theorem RankRise.split (h : RankRise v w n) :
    ∃ p, ∀ i, i < n → (i < p → w i ≤ v i) ∧ (p ≤ i → v i ≤ w i) := by
  induction n with
  | zero => exact ⟨0,by intros; omega⟩
  | succ n ih =>
    by_cases l : v n ≤ w n
    · obtain ⟨p,s⟩ := ih (fun i j a b => h i j a (by omega))
      refine ⟨min p n,fun i hi => ?_⟩
      by_cases u : i < n
      · specialize s i u; omega
      · have : i = n := by omega
        subst i; omega
    · refine ⟨n+1,fun i hi => ⟨fun _ => ?_,by omega⟩⟩
      by_cases u : i < n
      · exact Nat.le_of_not_lt (fun q => l (h i n u (Nat.lt_succ_self n) q))
      · have : i = n := by omega
        subst i; omega

theorem productGap (a b c d : Nat) (ac : a < c) (bd : b ≤ d) :
    a*d+c*b ≤ a*b+c*d ∧ (a*d+c*b = a*b+c*d → b = d) := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le bd
  subst d
  rw [Nat.mul_add,Nat.mul_add c]
  cases k with
  | zero => simp
  | succ k =>
    have w : a*(k+1) < c*(k+1) := Nat.mul_lt_mul_of_pos_right ac (Nat.succ_pos k)
    omega

theorem momentOrder
    (s : ∀ i, i < n → (i < p → w i ≤ v i) ∧ (p ≤ i → v i ≤ w i)) :
    moment v n + 2*p*total w n ≤ moment w n + 2*p*total v n ∧
    (moment v n + 2*p*total w n = moment w n + 2*p*total v n →
      ∀ i, i < n → v i = w i) := by
  induction n with
  | zero => simp [total,moment]
  | succ n ih =>
    have r := ih (fun i l => s i (by omega))
    have t : (2*n+1)*v n + 2*p*w n ≤ (2*n+1)*w n + 2*p*v n ∧
        ((2*n+1)*v n + 2*p*w n = (2*n+1)*w n + 2*p*v n → v n = w n) := by
      have sn := s n (Nat.lt_succ_self n)
      by_cases a : n < p
      · have c := productGap (2*n+1) _ (2*p) _ (by omega) (sn.1 a)
        omega
      · have c := productGap (2*p) _ (2*n+1) _ (by omega) (sn.2 (by omega))
        omega
    rw [moment,moment,total,total,Nat.mul_add (2*p),Nat.mul_add (2*p)]
    refine ⟨by omega,fun eq i hi => ?_⟩
    by_cases a : i < n
    · exact r.2 (by omega) i a
    have : i = n := by omega
    subst i
    exact t.2 (by omega)

/-- An odd index weight avoids needing a separate equality case at
the change of order. -/
theorem momentUnique (h : RankRise v w n ∨ RankRise w v n) (e : total v n = total w n)
    (d : moment v n = moment w n) (hi : i < n) : v i = w i := by
  rcases h with h|h
  · obtain ⟨p,s⟩ := h.split
    exact (momentOrder s).2 (by rw [e,d]) i hi
  · obtain ⟨p,s⟩ := h.split
    exact ((momentOrder s).2 (by rw [e,d]) i hi).symm

theorem totalsBound (t : ∀ i, i < n → v i ≤ M) :
    total v n ≤ n*M ∧ moment v n ≤ n*n*M := by
  induction n with
  | zero => simp [total,moment]
  | succ n ih =>
    have a := ih (fun i hi => t i (by omega))
    have d := t n (Nat.lt_succ_self n)
    have e : (n+1)*(n+1) = n*n+(2*n+1) := by rw [Nat.mul_succ,Nat.succ_mul]; omega
    rw [total,moment,e,Nat.add_mul n 1 M,Nat.add_mul (n*n) _ M]
    have p := Nat.mul_le_mul_left (2*n+1) d
    simp only [Nat.one_mul]
    omega

variable {α : Type} {F : Features α} {xs : List α} {T : Nat → Cuts α}
  {b : Budget} {cmp q : Code} {x y : α} {h j : Nat}

def turns (F : Features α) (x y : α) :=
  ∀ i j, i < j → j < F.count → F.key i x < F.key i y → ¬ F.key j y < F.key j x

/-- Query names carry a pair as their left component. -/
def flagged (F : Features α) (x : α) :=
  match (F.name x).left with
  | .num _ => false
  | .pair _ _ => true

def Separated (F : Features α) (xs : List α) :=
  ∀ x ∈ xs, flagged F x → ∀ y ∈ xs, flagged F y → turns F x y ∨ turns F y x

theorem Separated.sub {ys : List α} (s : Separated F xs) (t : ys ⊆ xs) : Separated F ys :=
  fun x a b y c d => s x (t a) b y (t c) d

theorem reply.congr {K : Keys α} (eq : K.key x = K.key y) (c : Cuts α) :
    reply K x c = reply K y c := by
  induction c with
  | leaf => rfl
  | split _ _ _ _ a d => rw [reply,reply,eq,a,d]

theorem Bank.lt_key (k : Bank F h xs T F.count) (hi : i < F.count)
    (lt : F.codes T x i < F.codes T y i) : F.key i x < F.key i y := by
  by_cases l : F.key i y < F.key i x
  · exact False.elim (Nat.not_lt_of_ge (k.mono hi l) lt)
  by_cases a : F.key i x < F.key i y
  · exact a
  have eq := List.le_antisymm (List.not_lt.mp l) (List.not_lt.mp a)
  have u := reply.congr (K := F.atKey i) (x := x) (y := y) eq (T i)
  unfold Features.codes Features.rank at lt
  rw [u] at lt; omega

theorem Bank.rising (k : Bank F h xs T F.count) (t : turns F x y) :
    RankRise (F.codes T x) (F.codes T y) F.count :=
  fun i j a d l => Nat.le_of_not_lt fun g =>
    t i j a d (k.lt_key (by omega) l) (k.lt_key d g)

def Features.stats (F : Features α) (T : Nat → Cuts α) (x : α) (n : Nat) :=
  V.pair (.num (total (F.codes T x) n)) (.num (moment (F.codes T x) n))

def digest (F : Features α) (T : Nat → Cuts α) : Keys α where
  key x := [total (F.codes T x) F.count,moment (F.codes T x) F.count]
  name x := .pair (F.stats T x F.count) (F.name x)

theorem Bank.sameCodes (k : Bank F h xs T F.count) (s : Separated F xs)
    (ax : x ∈ xs) (bx : flagged F x) (ay : y ∈ xs) (byy : flagged F y)
    (eq : (digest F T).key x = (digest F T).key y) (lt : i < F.count) :
    F.codes T x i = F.codes T y i := by
  simp [digest] at eq
  exact momentUnique ((s x ax bx y ay byy).imp k.rising k.rising) eq.1 eq.2 lt

theorem deck.congr (s : ∀ i, i < n → v i = w i) {a z : Nat} (ha : a < n) (hz : z < n)
    (d : Nat) : deck v d a z = deck w d a z := by
  induction d generalizing a z with
  | zero => rfl
  | succ d ih =>
    have l := median_lt ha hz
    simp only [deck,s _ l,ih ha (z := median a z - 1) (by omega),ih l hz]

def Features.ceiling (F : Features α) :=
  F.count*F.count*width (F.scale+1)

theorem Bank.stats (k : Bank F h xs T F.count) (x : α) (le : n ≤ F.count) :
    total (F.codes T x) n ≤ F.ceiling ∧ moment (F.codes T x) n ≤ F.ceiling := by
  have t : ∀ i, i < n → F.codes T x i ≤ width (F.scale+1) := by
    intro i hi
    unfold Features.codes
    have := k.bound x (show i < F.count by omega)
    omega
  have d := totalsBound t
  have a := width_pos F.levels
  change 0 < F.count at a
  refine ⟨Nat.le_trans d.1 (Nat.mul_le_mul_right _ ?_),
    Nat.le_trans d.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le))⟩
  exact Nat.le_trans le (Nat.le_mul_of_pos_right _ a)

def Features.kinds (F : Features α) := (F.ceiling+1)*(F.ceiling+1)

theorem Bank.distinct {ys : List α} (k : Bank F h xs T F.count) (s : Strict (digest F T) ys) :
    ys.length ≤ F.kinds := by
  let R := List.range (F.ceiling+1)
  let f := fun x => (total (F.codes T x) F.count,moment (F.codes T x) F.count)
  have u : ∀ x y, f x = f y → (digest F T).key x = (digest F T).key y := by
    simp [f,digest]
  have t : ∀ x ∈ ys, f x ∈ R.flatMap (fun i => R.map (Prod.mk i)) := by
    intro x _
    have r := k.stats x (Nat.le_refl _)
    refine List.mem_flatMap.mpr ⟨(f x).1,?_,List.mem_map.mpr ⟨(f x).2,?_,rfl⟩⟩
    · exact List.mem_range.mpr (Nat.lt_succ_of_le r.1)
    · exact List.mem_range.mpr (Nat.lt_succ_of_le r.2)
  have b := s.count _ f u t
  exact Nat.le_trans b (by simpa [R,Features.kinds] using
    (flatBound (xs := R) (g := fun i => R.map (Prod.mk i))
      (k := F.ceiling+1) (by intro i m; simp [R])))

def statsBody (cmp : Code) :=
  let a := arg.R.minus (lit 1)
  let w := (a.plus a).plus (lit 1)
  let call := arg.L.fork a
  let left := call.seq .again
  let rank := (call.seq (.fn (readBody cmp))).L
  let add := (arg.L.L.L.plus arg.L.R).fork (arg.L.L.R.plus (arg.R.times arg.L.R))
  Code.test arg.R (((left.fork rank).fork w).seq add) ((lit 0).fork (lit 0))

def statsBill (F : Features α) (j n : Nat) := n*(readCost F j+1)+1

theorem statsRun (f : Feasible b cmp F j) (k : Bank F h xs T F.count)
    (space : F.ceiling ≤ b.cap) (x : α) (le : n ≤ F.count) (p : Code) :
    Work b p (.fn (statsBody cmp)) (rankArg F T x n)
      (F.stats T x n) (statsBill F j n) := by
  induction n with
  | zero =>
    have e := Work.same b (statsBody cmp) (rankArg F T x 0)
    rw [statsBill,Nat.zero_mul]
    exact Work.enter (e.R.iszero (Work.zero.fork Work.zero))
  | succ n ih =>
    let P := statsBody cmp
    have e := Work.same b P (rankArg F T x (n+1))
    have a := e.R.minus (Work.lit f.one)
    have l := (e.L.fork a).use (ih (by omega)).again
    have r := (e.L.fork a).use (readRun f k x (show n < F.count by omega) P)
    have t := k.stats x le
    rw [total,moment] at t
    have t2 : 2 ≤ width (F.scale+1) := width_mono (show 1 ≤ F.scale+1 by omega)
    have na : n+n+1 ≤ b.cap := by
      have step := Nat.mul_le_mul (Nat.le_mul_of_pos_right F.count
        (show 0 < F.count from width_pos _)) t2
      unfold Features.ceiling at space
      omega
    have w := (a.plus a (by omega)).plus (Work.lit f.one) na
    let v := V.pair (.pair (F.stats T x n) (.num (F.codes T x n))) (.num (n+n+1))
    have d := Work.same b P v
    have i := d.L.L.L.plus d.L.R (show total (F.codes T x) n + F.codes T x n ≤ b.cap by omega)
    have j1 := d.R.times d.L.R (show (n+n+1)*F.codes T x n ≤ b.cap by rw [← Nat.two_mul]; omega)
    rw [← Nat.two_mul n] at j1
    have j2 := d.L.L.R.plus j1 (show moment (F.codes T x) n + (2*n+1)*F.codes T x n ≤ b.cap by omega)
    have z := ((l.fork r.L).fork w).seq (i.fork j2)
    exact Work.weaken (Work.enter (e.R.nz (by omega) z)) (by
      unfold statsBill; rw [Nat.succ_mul]; omega)

end RangeLIS.Blocks

/-!
Execute a packet by one prepared call. The output is a smaller search
interval or a coordinate on which the two codes collided.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {b : Budget} {n d a z : Nat} {x y : V}

def testArg (x y : V) (a z : Nat) := V.pair (.pair x y) (.pair (.num a) (.num z))

def narrow : Nat → V → V → Nat → Nat → V
  | 0, _, _, a, z => .pair (.num a) (.num z)
  | d+1, x, y, a, z =>
    if a < z then
      let i := median a z
      if x.left.read < y.left.read then narrow d x.right.left y.right.left a (i-1)
      else if y.left.read < x.left.read then narrow d x.right.right y.right.right i z
      else .num i
    else .pair (.num a) (.num z)

def narrowBody :=
  let left := arg.L.L
  let right := arg.L.R
  let a := arg.R.L
  let z := arg.R.R
  let i := midPoint a z
  let low := ((left.R.L.fork right.R.L).fork (a.fork (i.minus (lit 1)))).seq .again
  let high := ((left.R.R.fork right.R.R).fork (i.fork z)).seq .again
  let pick := Code.test (left.L.less right.L) low (.test (right.L.less left.L) high i)
  Code.test left.tag (.test (a.less z) pick arg.R) arg.R

inductive Deck : Nat → V → Prop
  | nil : Deck 0 (.num 0)
  | more {k : Nat} {l r : V} (i : Nat) : Deck k l → Deck k r → Deck (k+1) (binTree i l r)

theorem hasDeck (R : Nat → Nat) (d a z : Nat) : Deck d (deck R d a z) := by
  induction d generalizing a z with
  | zero => exact .nil
  | succ d ih => exact .more _ (ih _ _) (ih _ _)

theorem narrowRun (two : 2 ≤ b.cap) (cap : n ≤ b.cap)
    (hx : Deck d x) (hy : Deck d y) (ha : a < n) (hz : z < n) (p : Code) :
    Work b p (.fn narrowBody) (testArg x y a z) (narrow d x y a z) (d+1) := by
  induction d generalizing a z x y with
  | zero =>
    cases hx
    have e := Work.same b narrowBody (testArg (.num 0) y a z)
    exact Work.enter (e.L.L.atom e.R)
  | succ d ih =>
    cases hx
    rename_i l r i u v
    cases hy
    rename_i L R j w t
    have e := Work.same b narrowBody (testArg (binTree i l r) (binTree j L R) a z)
    have s := e.L.L
    have q := e.L.R
    rw [narrow]
    by_cases lt : a < z
    · rw [ite_eq_left lt]
      have k := medianRun e.R.L e.R.R cap two ha hz
      have h := median_lt ha hz
      change Work _ _ _ _
        (if i < j then narrow d l L a (median a z - 1) else
          if j < i then narrow d r R (median a z) z else V.num (median a z)) _
      apply Work.enter
      apply s.node
      apply e.R.L.lt e.R.R lt
      by_cases first : i < j
      · rw [ite_eq_left first]
        have next := (s.R.L.fork q.R.L).fork (e.R.L.fork (k.minus (Work.lit (show 1 ≤ b.cap by omega))))
        exact s.L.lt q.L first (next.use (ih u w ha (show median a z - 1 < n by omega)).again)
      rw [ite_eq_right first]
      apply s.L.ge q.L (Nat.le_of_not_lt first)
      by_cases last : j < i
      · rw [ite_eq_left last]
        have next := (s.R.R.fork q.R.R).fork (k.fork e.R.R)
        exact q.L.lt s.L last (next.use (ih v t h hz).again)
      rw [ite_eq_right last]
      exact q.L.ge s.L (Nat.le_of_not_lt last) (k.weaken (by omega))
    rw [ite_eq_right lt]
    exact Work.weaken (Work.enter (s.node (e.R.L.ge e.R.R (Nat.le_of_not_lt lt) e.R))) (by omega)

variable {R S : Nat → Nat} {u h : Nat} {v : V}

/-- A pair of codes may fail to settle an inequality only when equal. -/
def Decisions (n u : Nat) (R S : Nat → Nat) :=
  ∀ i, 0 < i → i < n → (R i < S i → u < i) ∧ (S i < R i → i ≤ u)

inductive Step (n u h : Nat) (R S : Nat → Nat) : V → Prop
  | clash {i : Nat} : 0 < i → i < n → R i = S i → Step n u h R S (.num i)
  | next {a z : Nat} : a ≤ u → u ≤ z → z < n → z < a + width h →
    Step n u h R S (.pair (.num a) (.num z))

theorem stepRun (ok : Decisions n u R S) (lo : a ≤ u) (hi : u ≤ z) (hz : z < n)
    (span : z < a + width h) (d : Nat) :
    Step n u (h-d) R S (narrow d (deck R d a z) (deck S d a z) a z) := by
  induction d generalizing a z h with
  | zero => exact .next lo hi hz span
  | succ d ih =>
    by_cases az : a < z
    · cases h with
      | zero => simp at span; omega
      | succ h =>
        let i := median a z
        obtain ⟨il,ir⟩ := median_split az
        have ip : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le _) il
        have im : i < n := Nat.lt_of_le_of_lt ir hz
        obtain ⟨l,r⟩ := ok i ip im
        rw [Nat.succ_sub_succ_eq_sub,narrow,ite_eq_left az]
        change Step _ _ _ R S (if R i < S i then
          narrow d (deck R d a (i-1)) (deck S d a (i-1)) a (i-1) else
          if S i < R i then narrow d (deck R d i z) (deck S d i z) i z else .num i)
        rw [width_next] at span
        by_cases lt : R i < S i
        · rw [ite_eq_left lt]
          have e := l lt
          exact ih lo (by omega : u ≤ i-1) (by omega) (by unfold i median; omega)
        rw [ite_eq_right lt]
        by_cases gt : S i < R i
        · rw [ite_eq_left gt]
          exact ih (r gt) hi hz (by unfold i median; omega)
        rw [ite_eq_right gt]
        exact .clash ip im (by omega)
    rw [narrow,ite_eq_right az]
    exact .next lo hi hz (by have := width_pos (h-(d+1)); omega)

end RangeLIS.Blocks

/-!
Tabulate comparisons against the distinct vectors realized in a state.
No enumeration of arbitrary vectors is needed.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {F : Features α} {xs ys : List α} {T : Nat → Cuts α}
  {b c : Budget} {cmp p : Code} {x y : α} {h j a z : Nat}

def chooseDigest (cmp : Code) :=
  let stats := (arg.fork arg.L.L.L.R).seq (.fn (statsBody cmp))
  Code.test arg.R.L.tag ((stats.fork arg.R).fork (lit 0)) (lit 0)

def picked (F : Features α) (x : α) : List α := if flagged F x then [x] else []

theorem pickSize (F : Features α) (x : α) : (picked F x).length ≤ 1 := by
  unfold picked; split <;> simp

theorem pickMem : x ∈ xs.flatMap (picked F) ↔ x ∈ xs ∧ flagged F x := by
  simp [picked,List.mem_flatMap]

theorem pickRun (f : Feasible b cmp F j) (k : Bank F h xs T F.count)
    (space : F.ceiling ≤ b.cap) (x : α) (p : Code) :
    Work b p (chooseDigest cmp) (.pair (F.table T) (F.name x)) (line (digest F T).name (picked F x))
      (statsBill F j F.count) := by
  have e := Work.same b p (V.pair (F.table T) (F.name x))
  have s := (e.fork e.L.L.L.R).use (statsRun f k space x (Nat.le_refl _) p)
  have t := e.R.L
  change Wire _ _ _ _ (F.name x).left at t
  unfold picked flagged
  cases eq : (F.name x).left with
  | num i =>
    rw [eq] at t
    exact t.atom (Work.zero.weaken (Nat.zero_le _))
  | pair i a =>
    rw [eq] at t
    exact Work.weaken (t.node ((s.fork e.R).fork Work.zero)) (by omega)

def compareDigest :=
  let x := arg.R.L.L
  let y := arg.R.R.L
  Code.test (x.L.equal y.L) (x.R.less y.R) (x.L.less y.L)

theorem digestOrder {i j a d : Nat} :
    [i,a] < [j,d] ↔ i < j ∨ (i = j ∧ a < d) := by
  constructor
  · intro h
    cases h with
    | rel l => exact .inl l
    | cons l =>
      cases l with
      | rel l => exact .inr ⟨rfl,l⟩
      | cons l => cases l
  · rintro (lt|⟨rfl,lt⟩)
    · exact List.Lex.rel lt
    · exact List.Lex.cons (List.Lex.rel lt)

theorem digestCompare (b : Budget) (F : Features α) (T : Nat → Cuts α) :
    CanCompare b compareDigest (.num 0) (digest F T) 0 := by
  intro x y p
  have e := Work.same b p (V.pair (.num 0) (.pair ((digest F T).name x) ((digest F T).name y)))
  have a := e.R.L.L
  have d := e.R.R.L
  let r := F.codes T x
  let s := F.codes T y
  rw [show (digest F T).key x = [total r F.count,moment r F.count] from rfl,
    show (digest F T).key y = [total s F.count,moment s F.count] from rfl]
  by_cases t : total r F.count = total s F.count
  · have run := (a.R.fork d.R).seq (Work.op .lt)
    refine ⟨_,?_,a.L.equal d.L (congrArg V.num t) run⟩
    change (if moment r F.count < moment s F.count then 1 else 0) ≠ 0 ↔ _
    rw [digestOrder]
    simp [t]
  · have run := (a.L.fork d.L).seq (Work.op .lt)
    refine ⟨_,?_,a.L.different d.L (by intro q; exact t (V.num.inj q)) run⟩
    change (if total r F.count < total s F.count then 1 else 0) ≠ 0 ↔ _
    rw [digestOrder]
    simp [t]

def fullDeck (F : Features α) (T : Nat → Cuts α) (x : α) :=
  deck (F.codes T x) F.depth 0 (F.count-1)

def paired (F : Features α) (T : Nat → Cuts α) (x y : α) :=
  testArg (fullDeck F T x) (fullDeck F T y) 0 (F.count-1)

def resolution (F : Features α) (T : Nat → Cuts α) (x y : α) :=
  narrow F.depth (fullDeck F T x) (fullDeck F T y) 0 (F.count-1)

def packedPair (cmp : Code) :=
  let t := arg.L.L
  let k := (lit 0).fork (t.L.L.R.minus (lit 1))
  let table := t.L.R.R.fork k
  let left := (arg.L.fork table).seq (.fn (packetBody cmp))
  let right := ((t.fork arg.R.R).fork table).seq (.fn (packetBody cmp))
  (left.fork right).fork k

def pairCode (cmp : Code) := (packedPair cmp).seq (.fn narrowBody)

def packedBill (F : Features α) (j : Nat) := packetBill F j F.depth + packetBill F j F.depth

def pairBill (F : Features α) (j : Nat) := packedBill F j + (F.depth+1)

def pairArgs (F : Features α) (T : Nat → Cuts α) (x y : α) :=
  V.pair (.pair (F.table T) (F.name x)) ((digest F T).name y)

theorem Features.last (F : Features α) : F.count-1 < F.count := by
  have a : 0 < F.count := width_pos _
  omega

theorem packedRun (f : Feasible b cmp F j) (k : Bank F h xs T F.count) (x y : α) (p : Code) :
    Work b p (packedPair cmp) (pairArgs F T x y) (paired F T x y) (packedBill F j) := by
  have e := Work.same b p (pairArgs F T x y)
  have l := Work.zero.fork (e.L.L.L.L.R.minus (Work.lit f.one))
  have t := e.L.L.L.R.R.fork l
  have z : 0 < F.count := width_pos _
  have a := (e.L.fork t).use (packetRun f k x F.depth z F.last p)
  have d := ((e.L.L.fork e.R.R).fork t).use (packetRun f k y F.depth z F.last p)
  exact Work.weaken ((a.fork d).fork l) (by unfold packedBill; omega)

theorem onePair (f : Feasible b cmp F j) (T : Nat → Cuts α) (x y : α) (p : Code) :
    Work b p (.fn narrowBody) (paired F T x y) (resolution F T x y) (F.depth+1) :=
  narrowRun f.two f.space (hasDeck ..) (hasDeck ..) (width_pos _) F.last p

def innerCompare (cmp : Code) :=
  ((arg.L.L.fork arg.R).fork arg.L.R).seq (warm (pairCode cmp))

def allPairs (cmp : Code) :=
  let keys := (gather (chooseDigest cmp))
  let sort := ((lit 0).fork keys).seq (sortCode compareDigest)
  sort.keep (((arg.R.L.fork arg.L).fork arg.R.R).seq (warm (innerCompare cmp)))

def innerBill (F : Features α) (j : Nat) := F.kinds*(pairBill F j+1)+1

def tableRate (F : Features α) (H j : Nat) :=
  statsBill F j F.count + 8*(H+1) + innerBill F j + 7

theorem innerRun (f : Feasible b cmp F j) (k : Bank F h xs T F.count)
    (sm : ys.length ≤ F.kinds) (x : α) (p : Code) :
    Work b p (innerCompare cmp)
      (.pair (.pair (F.table T) (line (digest F T).name ys)) (F.name x))
      (.num 0) (innerBill F j) := by
  have e := Work.same b p (V.pair (.pair (F.table T) (line (digest F T).name ys)) (F.name x))
  have t := warmRun (e := (digest F T).name) (xs := ys) (v := .pair (F.table T) (F.name x))
    (p := pairCode cmp)
    (fun y _ => ⟨_,(packedRun f k x y _).seq (onePair f T x y _)⟩) p
  apply Work.weaken (((e.L.L.fork e.R).fork e.L.R).use t)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ sm)

def Settled (b : Budget) (F : Features α) (T : Nat → Cuts α) (xs : List α) :=
  ∀ x ∈ xs, ∀ y ∈ xs, flagged F y → ∀ p,
    Wire b p (.fn narrowBody) (paired F T x y) (resolution F T x y)

theorem allPairsRun {H : Nat} (f : Feasible b cmp F j) (k : Bank F h xs T F.count)
    (sz : xs.length ≤ width H) (pos : 0 < xs.length)
    (space : F.ceiling ≤ b.cap) (p : Code) :
    Work b p (allPairs cmp) (readyInput F T xs) (.num 0) (xs.length*tableRate F H j) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c p (allPairs cmp) (readyInput F T xs) →
      Separated F xs → Settled c F T xs := by
  let got := xs.flatMap (picked F)
  have sm : got.length ≤ xs.length := by
    simpa only [Nat.mul_one] using flatBound (xs := xs) (g := picked F) (fun x _ => pickSize F x)
  have gather := gatherRun (xs := xs) (e := F.name) (v := F.table T) (g := picked F)
    (z := (digest F T).name) (fun x _ => pickSize F x) (fun x _ => pickRun f k space x _) p
  obtain ⟨ys,a,sort⟩ := sortRun (digestCompare b F T) (Nat.le_trans sm sz) p
  have pre := (Work.zero.fork gather).seq sort
  have e := Work.same b p (readyInput F T xs)
  let ctx := V.pair (F.table T) (line (digest F T).name ys)
  have w := Work.same b p (V.pair (line (digest F T).name ys) (readyInput F T xs))
  have prep := warmRun (e := F.name) (xs := xs) (v := ctx)
    (fun x _ => ⟨_,innerRun f k (k.distinct a.sorted) x _⟩) p
  constructor
  · apply Work.weaken (pre.keep (((w.R.L.fork w.L).fork w.R.R).use prep))
    have up := Nat.mul_le_mul_right (H+1) (Nat.mul_le_mul_right 8 sm)
    unfold tableRate gatherCost sortSteps
    rw [Nat.mul_add xs.length _ 7,Nat.mul_add xs.length _ (innerBill F j),
      Nat.mul_add xs.length _ (8*(H+1)),←Nat.mul_assoc xs.length 8]
    rw [Nat.mul_succ xs.length (innerBill F j)]
    simp only [Nat.mul_add xs.length (statsBill F j F.count + 1) 2,
      Nat.mul_succ xs.length (statsBill F j F.count),Nat.mul_zero,Nat.zero_add]
    omega
  intro c eq hot sep x hx y hy hy' q
  obtain ⟨u,m,d⟩ := a.covers y (pickMem.mpr ⟨hy,hy'⟩)
  obtain ⟨hu,flag⟩ := pickMem.mp (a.subset m)
  have same : fullDeck F T y = fullDeck F T u :=
    deck.congr (fun i l => k.sameCodes sep hy hy' hu flag d l) (width_pos _) F.last F.depth
  have after := recover hot (pre.fork e) eq
  have e := Work.same c p (V.pair (line (digest F T).name ys) (readyInput F T xs))
  have outer := warmCached (e := F.name) (after.after ((e.R.L.fork e.L).fork e.R.R)) hx
  have n := Work.same c (warmBody (innerCompare cmp)) (V.pair ctx (F.name x))
  have inner := warmCached (e := (digest F T).name)
    (outer.after ((n.L.L.fork n.R).fork n.L.R)) m
  have call := recover inner (packedRun f k x u _) eq
  unfold paired resolution
  rw [same]
  exact (call.result (onePair f T x u _) eq).reframe

end RangeLIS.Blocks
