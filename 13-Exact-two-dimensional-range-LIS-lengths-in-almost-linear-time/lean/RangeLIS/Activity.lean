module

public import RangeLIS.Tables

@[expose] public section

/-!
How a consecutive block of candidates becomes active and how to find its interval.
-/

/-!
A contest between split positions. The smallest maximizer wins.
Its movement within a row and the permanent loss of a candidate
between two better sites will be used separately.
-/

namespace RangeLIS

abbrev FieldOfScores := Nat → Nat → Curve

def InBand (a b t : Nat) : Prop := a ≤ t ∧ t < b

structure Wins (p : Curve) (a b t : Nat) : Prop where
  mem : InBand a b t
  best : ∀ u, InBand a b u → p u ≤ p t
  tie : ∀ u, InBand a b u → u < t → p u < p t

variable {p q : Curve} {a b c d l m r t u : Nat}

theorem Wins.unique (h : Wins p a b t) (j : Wins p a b u) : t = u := by
  have := h.best _ j.mem
  have := j.best _ h.mem
  rcases Nat.lt_trichotomy t u with lt|eq|gt
  · have := j.tie _ h.mem lt; omega
  · exact eq
  · have := h.tie _ j.mem gt; omega

theorem Wins.shrink (h : Wins p a b t) (ac : a ≤ c) (db : d ≤ b)
    (w : InBand c d t) : Wins p c d t := by
  exact ⟨w,fun v hv => h.best v ⟨by have := hv.1; omega,by have := hv.2; omega⟩,
    fun v hv => h.tie v ⟨by have := hv.1; omega,by have := hv.2; omega⟩⟩

theorem Wins.move (h : Wins p a b t) (j : Wins q a b u)
    (incr : ∀ i k, a ≤ i → i ≤ k → k < b → p i + q k ≤ p k + q i) :
    u ≤ t := by
  by_cases e : t < u
  · have := incr _ _ h.mem.1 (Nat.le_of_lt e) j.mem.2
    have := h.best _ j.mem
    have := j.tie _ h.mem e
    omega
  omega

theorem Wins.pick (h : Wins p l m t) (j : Wins p m r u) :
    Wins p l r (if p t < p u then u else t) := by
  have ht := h.mem
  have hu := j.mem
  unfold InBand at *
  split
  · refine ⟨by unfold InBand; omega,?_,?_⟩
    · intro i hi
      unfold InBand at hi
      by_cases im : i < m
      · have := h.best i ⟨by omega,im⟩; omega
      exact j.best i ⟨by omega,by omega⟩
    · intro i hi iu
      unfold InBand at hi
      by_cases im : i < m
      · have := h.best i ⟨by omega,im⟩; omega
      exact j.tie i ⟨by omega,by omega⟩ iu
  · refine ⟨by unfold InBand; omega,?_,?_⟩
    · intro i hi
      unfold InBand at hi
      by_cases im : i < m
      · exact h.best i ⟨by omega,im⟩
      have := j.best i ⟨by omega,by omega⟩; omega
    · intro i hi it
      exact h.tie i ⟨hi.1,by omega⟩ it

theorem Wins.first (a b : Nat) (ab : a < b) (e : ∀ i, InBand a b i → p i ≤ p a) :
    Wins p a b a := ⟨⟨Nat.le_refl _,ab⟩,e,fun _ hi lt => False.elim (Nat.not_le.mpr lt hi.1)⟩

def selectMax (p : Curve) (l : Nat) : Nat → Nat
  | 0 => l
  | i+1 =>
    let u := selectMax p l i
    if p u < p (l+i) then l+i else u

theorem selectMax_ok (p : Curve) (l i : Nat) :
    Wins p l (l+(i+1)) (selectMax p l (i+1)) := by
  induction i with
  | zero =>
    simp only [selectMax,Nat.add_zero,Nat.lt_irrefl,ite_false]
    exact Wins.first _ _ (by omega) fun j h => by
      rw [show j = l by unfold InBand at h; omega]
      exact Nat.le_refl _
  | succ i ih =>
    let t := l+(i+1)
    have hi : Wins p t (t+1) t := Wins.first _ _ (by omega) fun j h => by
      rw [show j = t by unfold InBand at h; omega]
      exact Nat.le_refl _
    exact ih.pick hi

def victor (p : Curve) (a b : Nat) := selectMax p a (b-a)

theorem victor_ok (p : Curve) (ab : a < b) : Wins p a b (victor p a b) := by
  have h := selectMax_ok p a (b-a-1)
  rwa [show b-a-1+1=b-a by omega,show a+(b-a)=b by omega] at h

/-- All coordinates are natural. The concrete scores clamp unused columns.
The last condition prevents a middle position from winning once it loses
on both sides in an earlier row. -/
structure Contest (P : FieldOfScores) (l r : Nat) : Prop where
  span : l < r
  drift : ∀ x X y Y, x ≤ X → y ≤ Y → ∀ i j, l ≤ i → i ≤ j → j < r →
    P x y i + P X Y j ≤ P x y j + P X Y i
  step : ∀ x y i, InBand l r i →
    P x y i ≤ P x (y+1) i ∧ P x (y+1) i ≤ P x y i + 1
  bury : ∀ x X y Y i j k, x ≤ X → l ≤ i → i < j → j < k → k < r →
    P x y j ≤ P x y i → P x y j < P x y k →
    P X Y j ≤ P X Y i ∨ P X Y j < P X Y k

def leader (P : FieldOfScores) (l r x y : Nat) := victor (P x y) l r

namespace Contest

variable {P : FieldOfScores} (h : Contest P l r) {x X y Y : Nat}
include h

theorem wins (x y : Nat) : Wins (P x y) l r (leader P l r x y) :=
  victor_ok _ h.span

theorem mono (xs : x ≤ X) (ys : y ≤ Y) :
    leader P l r X Y ≤ leader P l r x y :=
  (h.wins x y).move (h.wins X Y) (h.drift _ _ _ _ xs ys)

theorem excluded (xs : x ≤ X) (y Y i k : Nat) (il : l ≤ i)
    (ij : i < leader P l r X Y) (jk : leader P l r X Y < k) (kr : k < r)
    (left : P x y (leader P l r X Y) ≤ P x y i)
    (right : P x y (leader P l r X Y) < P x y k) : False := by
  have h1 := (h.wins X Y).tie i ⟨il,by omega⟩ ij
  have h2 := (h.wins X Y).best k ⟨by omega,kr⟩
  have := h.bury _ _ _ Y _ _ _ xs il ij jk kr left right
  omega

/-- A one-column transition cannot jump over any future winner. -/
theorem cannot_skip (xs : x ≤ X) (y Y : Nat)
    (lo : leader P l r x (y+1) < leader P l r X Y)
    (hi : leader P l r X Y < leader P l r x y) : False := by
  let i := leader P l r x (y+1)
  let j := leader P l r X Y
  let k := leader P l r x y
  have wi := h.wins x (y+1)
  have wj := h.wins X Y
  have wk := h.wins x y
  have a : P x (y+1) j ≤ P x (y+1) i := wi.best _ wj.mem
  have b : P x y j < P x y k := wk.tie _ wj.mem hi
  by_cases le : P x y j ≤ P x y i
  · exact h.excluded xs y Y i k wi.mem.1 lo hi wk.mem.2 le b
  · have := h.step x y i wi.mem
    have := h.step x y j wj.mem
    have := h.step x y k wk.mem
    exact h.excluded xs (y+1) Y i k wi.mem.1 lo hi wk.mem.2 a (by change P x (y+1) j < P x (y+1) k; omega)

end Contest
end RangeLIS

/-! Specification of the first true position in a half-open interval. -/

namespace RangeLIS

/-- The right endpoint is the sentinel if there is no occurrence. -/
structure First (P : Nat → Prop) (lo hi at' : Nat) : Prop where
  start : lo ≤ at'
  stop : at' ≤ hi
  hit : at' < hi → P at'
  skip : ∀ j, lo ≤ j → j < at' → ¬ P j

end RangeLIS

/-! A lower bound search with a supplied fixed piece of code.
If the predicate never holds, the result is the upper endpoint. -/

namespace RangeLIS
open Code

def Tests (b : Budget) (f p : Code) (x : V) (P : Prop) (t : Nat) : Prop :=
  ∃ i, (i ≠ 0 ↔ P) ∧ Work b f p x (.num i) t

def bracket (v : V) (l r : Nat) := V.pair v (.pair (.num l) (.num r))

def bisectBody (check : Code) : Code :=
  let l := arg.R.L
  let r := arg.R.R
  let m := l.plus ((r.minus l).quot (.lit 2))
  let ask := (arg.L.fork m).seq check
  let run := fun a b => (arg.L.fork (a.fork b)).seq .again
  .test (r.minus l) (.test ask (run l m) (run (m.plus (.lit 1)) r)) l

def bisectCode (check : Code) := Code.fn (bisectBody check)

def bisectCost (H t : Nat) := (H+1)*(t+1)

variable {b : Budget} {f p q r : Code} {x v : V} {i j t u H l a : Nat} {P : Nat → Prop}

theorem Work.testLT (c : Work b f p x (.num i) t) (d : Work b f q x (.num j) u) :
    Tests b f (p.less q) x (i < j) (t+u) := by
  refine ⟨if i < j then 1 else 0,?_,(c.fork d).seq (Work.op .lt)⟩
  split <;> omega

theorem Tests.weaken {P : Prop} (h : Tests b f p x P t) (le : t ≤ u) : Tests b f p x P u := by
  obtain ⟨k,e,m⟩ := h
  exact ⟨k,e,m.weaken le⟩

theorem bisect_work {r : Nat} (hp : 2 ≤ b.cap) (lr : l ≤ r) (rc : r ≤ b.cap)
    (span : r-l < width H)
    (mono : ∀ i j, l ≤ i → i ≤ j → j < r → P i → P j)
    (check p : Code)
    (cost : ∀ i, l ≤ i → i < r → Tests b (bisectBody check) check (.pair v (.num i)) (P i) t) :
    ∃ k, First P l r k ∧ Work b p (bisectCode check) (bracket v l r) (.num k) (bisectCost H t) := by
  induction H generalizing l r with
  | zero =>
    rw [width_zero] at span
    have eq : l = r := by omega
    subst r
    have e := Work.same b (bisectBody check) (bracket v l l)
    have z := (e.R.R.minus e.R.L).out (congrArg V.num (Nat.sub_self l))
    have d : Wire b (bisectBody check) (bisectBody check) (bracket v l l) (.num l) :=
      z.iszero e.R.L
    exact ⟨l,⟨Nat.le_refl _,Nat.le_refl _,by omega,fun j lo hi => by omega⟩,
      (Work.enter d).weaken (by simp [bisectCost])⟩
  | succ H ih =>
    have e := Work.same b (bisectBody check) (bracket v l r)
    have z := e.R.R.minus e.R.L
    by_cases same : l = r
    · subst r
      have d : Wire b (bisectBody check) (bisectBody check) (bracket v l l) (.num l) :=
        (z.out (congrArg V.num (Nat.sub_self l))).iszero e.R.L
      exact ⟨l,⟨Nat.le_refl _,Nat.le_refl _,by omega,fun j lo hi => by omega⟩,
        (Work.enter d).weaken (Nat.mul_pos (by omega) (by omega))⟩
    let m := l+(r-l)/2
    have ml : l ≤ m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    have w := e.R.L.plus (z.quot (Work.lit hp)) (by omega : m ≤ b.cap)
    obtain ⟨res,ok,run⟩ := cost m ml mr
    have ask := (e.L.fork w).use run
    rw [width_next] at span
    have splitCost : bisectCost (H+1) t = t+bisectCost H t+1 := by
      rw [bisectCost,bisectCost,Nat.succ_mul (H+1)]
      omega
    rw [splitCost]
    by_cases yes : P m
    · obtain ⟨k,fst,h⟩ := ih ml (by omega) (by unfold m; omega)
        (fun i j li ij jm => mono i j li ij (by omega)) (fun i li im => cost i li (by omega))
      have next := (e.L.fork (e.R.L.fork w)).use h.again
      refine ⟨k,⟨fst.start,Nat.le_trans fst.stop (Nat.le_of_lt mr),?_,fst.skip⟩,?_⟩
      · intro _
        rcases Nat.lt_or_eq_of_le fst.stop with km|km
        · exact fst.hit km
        · rwa [km]
      · apply Work.enter
        exact z.nz (by omega : r-l ≠ 0) (ask.yes (ok.mpr yes) next)
    · obtain ⟨k,fst,h⟩ := ih (l := m+1) (r := r) mr rc (by unfold m; omega)
        (fun i j mi ij jr => mono i j (by omega) ij jr)
        (fun i mi ir => cost i (by omega) ir)
      have inc := w.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega : m+1 ≤ b.cap)
      have next := (e.L.fork (inc.fork e.R.R)).use h.again
      refine ⟨k,⟨Nat.le_trans (by omega) fst.start,fst.stop,fst.hit,?_⟩,?_⟩
      · intro j lo hi hP
        rcases Nat.lt_or_ge m j with mj|jm
        · exact fst.skip _ mj hi hP
        · exact yes (mono j m lo jm mr hP)
      · have zr : res = 0 := by apply Classical.byContradiction; exact fun ne => yes (ok.mp ne)
        apply Work.enter
        exact z.nz (by omega : r-l ≠ 0) (ask.no zr next)

end RangeLIS

/-! A consecutive block of split positions can win on an interval of rows.
The first eligible row and the first permanently inactive row are found by
monotone predicates. A column search suffices to test a row in between. -/

namespace RangeLIS

def ActiveAt (P : FieldOfScores) (l r N a b x : Nat) : Prop :=
  ∃ y ≤ N, InBand a b (leader P l r x y)

def Reaches (P : FieldOfScores) (l r N b x : Nat) : Prop := leader P l r x N < b

def Epoch (P : FieldOfScores) (l r N a b i j : Nat) : Prop :=
  ∀ x, x < N → (InBand i j x ↔ ActiveAt P l r N a b x)

namespace Contest

variable {P : FieldOfScores} {l r x X N a b i j y : Nat} (h : Contest P l r)
include h

theorem reaches (xs : x ≤ X) (e : Reaches P l r N b x) : Reaches P l r N b X :=
  Nat.lt_of_le_of_lt (h.mono xs (Nat.le_refl N)) e

theorem active_reach (g : ActiveAt P l r N a b x) : Reaches P l r N b x := by
  obtain ⟨y,hy,e⟩ := g
  exact Nat.lt_of_le_of_lt (h.mono (Nat.le_refl _) hy) e.2

omit h in
theorem first_inside (reach : Reaches P l r N b x)
    (fst : First (fun y => leader P l r x y < b) 0 N y) :
    leader P l r x y < b := by
  rcases Nat.lt_or_eq_of_le fst.stop with lt|eq
  · exact fst.hit lt
  · rw [eq]; exact reach

theorem active_test (reach : Reaches P l r N b x)
    (fst : First (fun y => leader P l r x y < b) 0 N y) :
    leader P l r x y < a ↔ ¬ ActiveAt P l r N a b x := by
  constructor
  · rintro lt ⟨z,zN,good⟩
    rcases Nat.lt_or_ge z y with zy|yz
    · exact fst.skip z (Nat.zero_le _) zy good.2
    have := h.mono (Nat.le_refl x) yz
    have := good.1
    omega
  · intro fail
    exact Nat.lt_of_not_ge fun ge => fail ⟨y,fst.stop,ge,Contest.first_inside reach fst⟩

/-- The first occurrence can be used even when testing a row earlier
than the one containing the known active position. -/
theorem active_prev (xs : x ≤ X) (reach : Reaches P l r N b x)
    (live : ActiveAt P l r N a b X) : ActiveAt P l r N a b x := by
  obtain ⟨Y,YN,hY⟩ := live
  have lower := hY.1
  have upper := hY.2
  suffices ∀ z, z ≤ N → leader P l r x z < b → ActiveAt P l r N a b x from
    this N (Nat.le_refl _) reach
  intro z
  induction z with
  | zero =>
    intro lo hi
    have := h.mono xs (Nat.zero_le Y)
    exact ⟨0,lo,by omega,hi⟩
  | succ z ih =>
    intro lo hi
    by_cases below : leader P l r x z < b
    · exact ih (by omega) below
    by_cases hit : a ≤ leader P l r x (z+1)
    · exact ⟨z+1,lo,hit,hi⟩
    exact False.elim (h.cannot_skip xs z Y (by omega) (by omega))

theorem epoch (start : First (Reaches P l r N b) 0 N i)
    (stop : First (fun x => ¬ ActiveAt P l r N a b x) i N j) :
    Epoch P l r N a b i j := by
  intro x hx
  constructor
  · intro hit
    exact Classical.byContradiction (stop.skip x hit.1 hit.2)
  · intro live
    have lo : i ≤ x := by
      exact Nat.le_of_not_lt fun xi => start.skip x (Nat.zero_le _) xi (h.active_reach live)
    refine ⟨lo,Nat.lt_of_not_ge fun jx => ?_⟩
    have ij := stop.start
    exact stop.hit (by omega) (h.active_prev jx (h.reaches ij (start.hit (by omega))) live)

end Contest
end RangeLIS

/-! Construct one activation interval. The common probe computes the
actual winner in a larger band. Its cost is charged at every invocation. -/

namespace RangeLIS
open Code

def epochArgs (ctx : V) (N a c : Nat) :=
  V.pair (.pair ctx (.num N)) (.pair (.num a) (.num c))

def entryCheck (probe : Code) :=
  ((arg.L.L.L.fork (arg.R.fork arg.L.L.R)).seq probe).less arg.L.R.R

def acrossCheck (probe : Code) :=
  ((arg.L.L.L.L.fork (arg.L.R.fork arg.R)).seq probe).less arg.L.L.R.R

def exitCheck (probe : Code) :=
  let y := (arg.fork ((lit 0).fork arg.L.L.R)).seq (bisectCode (acrossCheck probe))
  ((arg.L.L.L.fork (arg.R.fork y)).seq probe).less arg.L.R.L

def epochCode (probe : Code) :=
  let i := (arg.fork ((lit 0).fork arg.L.R)).seq (bisectCode (entryCheck probe))
  let j := (arg.R.fork (arg.L.fork arg.R.L.R)).seq (bisectCode (exitCheck probe))
  i.keep (arg.L.fork j)

def exitCost (H t : Nat) := bisectCost (H+1) t + t

def epochCost (H t : Nat) := bisectCost (H+1) t + bisectCost (H+1) (exitCost H t)

def Probes (b : Budget) (probe : Code) (ctx : V) (P : FieldOfScores)
    (l r N t : Nat) : Prop :=
  ∀ x y, x < N → y ≤ N → ∀ p, Work b p probe (.pair ctx (.pair (.num x) (.num y)))
    (.num (leader P l r x y)) t

variable {b : Budget} {probe : Code} {ctx : V} {P : FieldOfScores}
  {l r t H x a c : Nat}

theorem entry_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (h : Contest P l r)
    (pr : Probes b probe ctx P l r (width H) t) (a c : Nat) (p : Code) :
    ∃ i, First (Reaches P l r (width H) c) 0 (width H) i ∧
      Work b p (bisectCode (entryCheck probe))
        (bracket (epochArgs ctx (width H) a c) 0 (width H)) (.num i) (bisectCost (H+1) t) := by
  apply bisect_work hp (Nat.zero_le _) cap (by rw [width_next]; have := width_pos H; omega)
  · exact fun _ _ _ ij _ => h.reaches ij
  · intro x _ hx
    have e := Work.same b (bisectBody (entryCheck probe))
      (.pair (epochArgs ctx (width H) a c) (.num x))
    have z := (e.L.L.L.fork (e.R.fork e.L.L.R)).use (pr x _ hx (Nat.le_refl _) _)
    exact (z.testLT e.L.R.R).weaken (by omega)

theorem across_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (h : Contest P l r)
    (pr : Probes b probe ctx P l r (width H) t) (hx : x < width H)
    (a c : Nat) (p : Code) :
    ∃ y, First (fun y => leader P l r x y < c) 0 (width H) y ∧
      Work b p (bisectCode (acrossCheck probe))
        (bracket (.pair (epochArgs ctx (width H) a c) (.num x)) 0 (width H))
        (.num y) (bisectCost (H+1) t) := by
  let v := V.pair (epochArgs ctx (width H) a c) (.num x)
  apply bisect_work hp (Nat.zero_le _) cap (by rw [width_next]; have := width_pos H; omega)
  · intro i j _ ij _ hi
    exact Nat.lt_of_le_of_lt (h.mono (Nat.le_refl _) ij) hi
  · intro y _ hy
    have e := Work.same b (bisectBody (acrossCheck probe)) (.pair v (.num y))
    have w := (e.L.L.L.L.fork (e.L.R.fork e.R)).use (pr x y hx (Nat.le_of_lt hy) _)
    exact (w.testLT e.L.L.R.R).weaken (by omega)

theorem exit_check_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (h : Contest P l r)
    (pr : Probes b probe ctx P l r (width H) t) (hx : x < width H)
    (reach : Reaches P l r (width H) c x) (a : Nat) (p : Code) :
    Tests b p (exitCheck probe) (.pair (epochArgs ctx (width H) a c) (.num x))
      (¬ ActiveAt P l r (width H) a c x) (exitCost H t) := by
  let v := V.pair (epochArgs ctx (width H) a c) (.num x)
  have run := across_work hp cap h pr hx a c p
  obtain ⟨y,fst,w⟩ := run
  have e := Work.same b p v
  have yrun := (e.fork (Work.zero.fork e.L.L.R)).use w
  have winner := (e.L.L.L.fork (e.R.fork yrun)).seq (pr x y hx fst.stop p)
  rw [← h.active_test reach fst]
  exact (winner.testLT e.L.R.L).weaken (by unfold exitCost; omega)

theorem epoch_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (h : Contest P l r)
    (pr : Probes b probe ctx P l r (width H) t) (a c : Nat) (p : Code) :
    ∃ i j, Epoch P l r (width H) a c i j ∧ j ≤ width H ∧
      Work b p (epochCode probe) (epochArgs ctx (width H) a c)
        (.pair (.num i) (.num j)) (epochCost H t) := by
  let v := epochArgs ctx (width H) a c
  obtain ⟨i,fst,w⟩ := entry_work hp cap h pr a c p
  have run : ∃ j, First (fun x => ¬ ActiveAt P l r (width H) a c x) i (width H) j ∧
      Work b p (bisectCode (exitCheck probe)) (bracket v i (width H)) (.num j)
        (bisectCost (H+1) (exitCost H t)) := by
    apply bisect_work hp fst.stop cap (by rw [width_next]; have := width_pos H; omega)
    · intro x X ix xs ht no live
      exact no (h.active_prev xs (h.reaches ix (fst.hit (by omega))) live)
    · intro x ix hx
      exact exit_check_work hp cap h pr hx (h.reaches ix (fst.hit (by omega))) a _
  obtain ⟨j,last,z⟩ := run
  have e := Work.same b p v
  have u := Work.same b p (.pair (.num i) v)
  have low := (e.fork (Work.zero.fork e.L.R)).use w
  have high := (u.R.fork (u.L.fork u.R.L.R)).use z
  refine ⟨i,j,h.epoch fst last,last.stop,?_⟩
  exact low.keep ((u.L.fork high).weaken (by omega))

end RangeLIS

/-! Compare two arbitrary split positions by six prefix queries.
The left tree may be a normalized subtree. Its missing constant
offset has no effect on comparisons. -/

namespace RangeLIS
open Code

def readBody : Code :=
  let v := arg.L
  let i := arg.R.L
  let m := arg.R.R.quot (.lit 2)
  let small := (v.R.L.fork (i.fork m)).seq .again
  let big := (v.R.R.fork ((i.minus m).fork m)).seq .again
  .test v.R.tag (.test (i.less m) small (v.R.L.L.plus big)) (.test i v.L (.lit 0))

def readCode := Code.fn readBody

def scalesFor (H d s : Nat) (f g : Curve) :=
  V.pair (.pair (.num (width d)) (.num s)) (.pair (tab d s f) (.pair (.num (width H)) (tab H 0 g)))

/-- Increase the score at every positive left jump by N. This makes
the nonempty candidates selectable without clipping the interval. -/
def ranked (N : Nat) (f : Curve) : Curve :=
  fun i => f (i+1) + if f i < f (i+1) then N else 0

def rankCode : Code :=
  let u := arg.R.minus arg.L.L.R
  let get := fun i => (arg.L.R.L.fork (Code.fork i arg.L.L.L)).seq readCode
  let bonus : Code := .test (arg.L.L.less arg.L.R) arg.R.L.R.R.L (lit 0)
  ((get u).fork (get (u.plus (lit 1)))).keep (arg.L.R.plus bonus)

def weightCode : Code :=
  let z := arg.L.R.R.L
  let t := (z.minus (lit 1)).minus arg.R
  let right := (arg.L.R.R.R.fork (t.fork z)).seq readCode
  rankCode.plus right

def duelCode := ((arg.L.fork arg.R.L).seq weightCode).less ((arg.L.fork arg.R.R).seq weightCode)

def duelCost (H : Nat) := 6*(H+1)

def Judges (b : Budget) (D : V) (p : Curve) (l r e : Nat) :=
  ∀ i j, InBand l r i → InBand l r j → ∀ c, Tests b c duelCode
    (.pair D (.pair (.num i) (.num j))) (p i < p j) e

variable {d H s i l r m u e : Nat} {f g p : Curve} {D : V} {b : Budget}

theorem read_work (hp : 2 ≤ b.cap) (hf : Up f) (ok : f (s+width d) ≤ b.cap)
    (hi : i ≤ width d) (c : Code) :
    Work b c readCode (setArgs (tab d s f) i (width d)) (.num (f (s+i)-f s)) (d+1) := by
  induction d generalizing s i with
  | zero =>
    rw [width_zero] at hi
    have a := Work.same b readBody (setArgs (tab 0 s f) i (width 0))
    apply Work.enter
    apply a.L.R.atom
    by_cases eq : i = 0
    · subst i
      simp only [Nat.add_zero,Nat.sub_self]
      exact a.R.L.iszero Work.zero
    · exact a.R.L.nz eq (a.L.L.out (by rw [show i = 1 by omega]; rfl))
  | succ d ih =>
    have a := Work.same b readBody (setArgs (tab (d+1) s f) i (width (d+1)))
    have m := (a.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have v : Wire b readBody arg.L (setArgs (tab (d+1) s f) i (width (d+1))) (tab (d+1) s f) := a.L
    rw [width_next] at hi ok
    apply Work.enter
    apply v.R.node
    by_cases lt : i < width d
    · exact a.R.L.lt m lt ((v.tabFirst.fork (a.R.L.fork m)).use
        (ih (Nat.le_trans (hf _ _ (by omega)) ok) (Nat.le_of_lt lt)).again)
    · have z := (v.tabSecond.fork ((a.R.L.minus m).fork m)).use
        (ih (s := s+width d) (by rw [Nat.add_assoc]; exact ok)
          (by omega : i-width d ≤ width d)).again
      have add : mass d s f + (f (s+width d+(i-width d))-f (s+width d)) = f (s+i) - f s := by
        rw [show s+width d+(i-width d) = s+i by omega]
        have := mass_add d s hf
        have := hf (s+width d) (s+i) (by omega)
        omega
      have res := v.tabFirst.tabMass.sum z (by
        rw [add]; exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (hf _ _ (by omega)) ok))
      exact a.R.L.ge m (by omega) ((res.out (congrArg V.num add)).weaken (by omega))

def reward (N : Nat) (f g : Curve) : Curve := fun i => f i + g (N-i)

def priority (N : Nat) (f g : Curve) := reward (N-1) (ranked N f) g

theorem rank_work (hp : 2 ≤ b.cap) (hf : Up f) (ok : f (width H) + width H ≤ b.cap)
    (top : s+width d ≤ width H) (hi : s ≤ i) (it : i < s+width d) (g : Curve) (c : Code) :
    Work b c rankCode (.pair (scalesFor H d s f g) (.num i))
      (.num (ranked (width H) f i - f s)) (d+1+(d+1)) := by
  let x := V.pair (scalesFor H d s f g) (.num i)
  have a := Work.same b c x
  have cap : f (s+width d) ≤ b.cap := by have := hf _ _ top; omega
  have u := a.R.minus a.L.L.R
  have v := u.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega)
  have low := (a.L.R.L.fork (u.fork a.L.L.L)).use
    (read_work hp hf cap (by omega : i-s ≤ width d) c)
  have high := (a.L.R.L.fork (v.fork a.L.L.L)).use
    (read_work hp hf cap (by omega : i-s+1 ≤ width d) c)
  rw [Nat.add_sub_of_le hi] at low
  rw [show s+(i-s+1)=i+1 by omega] at high
  have y := Work.same b c (.pair (.pair (.num (f i-f s)) (.num (f (i+1)-f s))) x)
  have := hf _ _ hi
  have := hf i (i+1) (by omega)
  have := hf (i+1) (width H) (by omega)
  have bonus : Wire b c (.test (arg.L.L.less arg.L.R) arg.R.L.R.R.L (lit 0))
      (.pair (.pair (.num (f i-f s)) (.num (f (i+1)-f s))) x)
      (.num (if f i < f (i+1) then width H else 0)) := by
    split
    · exact y.L.L.lt y.L.R (by omega) y.R.L.R.R.L
    · exact y.L.L.ge y.L.R (by omega) Work.zero
  have h := y.L.R.plus bonus (by split <;> omega)
  exact (low.fork high).keep (h.out (by unfold ranked; congr 1; omega))

theorem weight_work (hp : 2 ≤ b.cap) (hf : Up f) (hg : Up g)
    (ok : f (width H) + width H + g (width H) ≤ b.cap) (dh : d ≤ H) (top : s+width d ≤ width H)
    (hi : s ≤ i) (it : i < s+width d) (c : Code) :
    Work b c weightCode (.pair (scalesFor H d s f g) (.num i))
      (.num (priority (width H) f g i - (f s + g 0))) (3*(H+1)) := by
  have a := Work.same b c (.pair (scalesFor H d s f g) (.num i))
  have x := rank_work hp hf (by omega) top hi it g c
  have z := (a.L.R.R.L.minus (Work.lit (by omega : 1 ≤ b.cap))).minus a.R
  have y := (a.L.R.R.R.fork (z.fork a.L.R.R.L)).use
    (read_work hp hg (by rw [Nat.zero_add]; omega : g (0+width H) ≤ b.cap)
      (by omega : width H-1-i ≤ width H) c)
  have := hf (i+1) (width H) (by omega)
  have := hg (width H-1-i) (width H) (by omega)
  have := hf s (i+1) (by omega)
  have := hg 0 (width H-1-i) (Nat.zero_le _)
  rw [Nat.zero_add] at y
  have le : f s ≤ ranked (width H) f i ∧ ranked (width H) f i ≤ f (width H)+width H := by
    unfold ranked
    split <;> omega
  exact ((x.sum y (by omega)).out (by unfold priority reward; congr 1; omega)).weaken (by omega)

theorem base_priority (hf : Up f) (hg : Up g) (hi : s ≤ i) (N : Nat) :
    f s + g 0 ≤ priority N f g i :=
  Nat.add_le_add (Nat.le_trans (hf s (i+1) (by omega)) (Nat.le_add_right ..)) (hg _ _ (Nat.zero_le _))

theorem judges (hp : 2 ≤ b.cap) (hf : Up f) (hg : Up g)
    (ok : f (width H) + width H + g (width H) ≤ b.cap) (dh : d ≤ H) (top : s+width d ≤ width H) :
    Judges b (scalesFor H d s f g) (priority (width H) f g) s (s+width d) (duelCost H) := by
  intro i j ti tj c
  have a := Work.same b c (.pair (scalesFor H d s f g) (.pair (.num i) (.num j)))
  have x := (a.L.fork a.R.L).use (weight_work hp hf hg ok dh top ti.1 ti.2 c)
  have y := (a.L.fork a.R.R).use (weight_work hp hf hg ok dh top tj.1 tj.2 c)
  have le : f s + g 0 ≤ priority (width H) f g i :=
    base_priority hf hg ti.1 _
  have le' : f s + g 0 ≤ priority (width H) f g j :=
    base_priority hf hg tj.1 _
  rw [show duelCost H = 3*(H+1)+3*(H+1) by unfold duelCost; omega]
  have eq : priority (width H) f g i < priority (width H) f g j ↔
      priority (width H) f g i - (f s + g 0) < priority (width H) f g j - (f s + g 0) := by omega
  rw [eq]
  exact x.testLT y

theorem Judges.restrict (a : Judges b D p l r e) (left : l ≤ m) (right : u ≤ r) :
    Judges b D p m u e := by
  intro i j hi hj
  exact a i j ⟨Nat.le_trans left hi.1,Nat.lt_of_lt_of_le hi.2 right⟩
    ⟨Nat.le_trans left hj.1,Nat.lt_of_lt_of_le hj.2 right⟩

end RangeLIS
