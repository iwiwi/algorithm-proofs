module

public import RangeLIS.Packets

@[expose] public section

/-!
Preparing every residual comparison problem. A state visits the bank,
each coordinate visits its rank tree, and each leaf visits a smaller state.
Their recursive calls use one dispatcher with three tags.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {F : Features α} {xs ys : List α} {T : Nat → Cuts α}
  {b : Budget} {cmp p : Code} {h j k i n r t : Nat} {v : V} {X : Cuts α}

def state (F : Features α) (xs : List α) := V.pair (.num 0) (F.request xs)
def visitLog (F : Features α) (T : Nat → Cuts α) (k : Nat) :=
  V.pair (.num 1) (.pair F.data (F.log T k))

def visitCut (F : Features α) (X : Cuts α) :=
  V.pair (.num 2) (.pair F.data (X.encode F.name))

def invoke (tag : Nat) (val : Code) := ((lit tag).fork (arg.R.L.fork val)).seq .again

def walkCut :=
  let low := invoke 2 arg.R.R.L.L
  let high := invoke 2 arg.R.R.L.R
  Code.test arg.R.R.L.tag ((low.fork high).seq (lit 0)) (invoke 0 arg.R.R.R)

def walkLog :=
  let now := invoke 2 arg.R.R.L
  let more := invoke 1 arg.R.R.R
  Code.test arg.R.R.tag ((now.fork more).seq (lit 0)) (lit 0)

def enterState (cmp : Code) :=
  let make := arg.R.seq (.fn (buildBank cmp))
  let pre := (arg.L.fork arg.R.R.R).seq ((warm (objectPrep cmp)).fork (allPairs cmp))
  let rest := ((lit 1).fork arg.L).seq .again
  Code.test arg.R.R.R.tag (make.keep ((pre.fork rest).seq (lit 0))) (lit 0)

def prepareBody (cmp : Code) :=
  Code.test arg.L (.test (arg.L.minus (lit 1)) walkCut walkLog) (enterState cmp)

def prepare (cmp : Code) := Code.fn (prepareBody cmp)

def Visits (b : Budget) (cmp : Code) (t : Nat) (x : V) :=
  Work b arg (prepare cmp) x (.num 0) t

theorem visitBranch (two : 2 ≤ b.cap)
    (run : Work b (prepareBody cmp) walkCut (visitCut F X) (.num 0) t) :
    Visits b cmp (t+1) (visitCut F X) := by
  have e := Work.same b (prepareBody cmp) (visitCut F X)
  exact Work.enter (e.L.nz (by exact Nat.succ_ne_zero _)
    ((e.L.minus (Work.lit (show 1 ≤ b.cap by omega))).nz (by exact Nat.succ_ne_zero _) run))

theorem visitAll (one : 1 ≤ b.cap)
    (run : Work b (prepareBody cmp) walkLog (visitLog F T k) (.num 0) t) :
    Visits b cmp (t+1) (visitLog F T k) := by
  have e := Work.same b (prepareBody cmp) (visitLog F T k)
  exact Work.enter (e.L.nz (by exact Nat.one_ne_zero) ((e.L.minus (Work.lit one)).iszero run))

def Children (b : Budget) (cmp : Code) (F : Features α) (h t : Nat) :=
  ∀ ys : List α, 0 < ys.length → ys.length ≤ width (h-F.scale) →
    Visits b cmp (ys.length*t) (state F ys)

def treeBill (n t : Nat) := n*(t+2)-1

theorem visitCutRun (two : 2 ≤ b.cap) (ht : Balanced k h ys X)
    (next : ∀ zs : List α, 0 < zs.length → zs.length ≤ width (h-k) →
      Visits b cmp (zs.length*t) (state F zs)) :
    Visits b cmp (treeBill ys.length t) (visitCut F X) := by
  induction ht with
  | @leaf zs d h pos bound =>
    have e := Work.same b (prepareBody cmp) (visitCut F (.leaf zs))
    have run := ((Work.zero.fork (e.R.L.fork e.R.R.R)).use (Work.again (next _ pos bound)))
    apply Work.weaken (visitBranch two (e.R.R.L.atom run))
    unfold treeBill; rw [Nat.mul_add]; omega
  | @split d h a x z L R l r left right =>
    rw [Nat.succ_sub_succ_eq_sub] at next
    have e := Work.same b (prepareBody cmp) (visitCut F (.split (width (d+1)) x L R))
    have lo := ((Work.lit two).fork (e.R.L.fork e.R.R.L.L)).use (Work.again (left next))
    have hi := ((Work.lit two).fork (e.R.L.fork e.R.R.L.R)).use (Work.again (right next))
    apply Work.weaken (visitBranch two (e.R.R.L.node ((lo.fork hi).seq Work.zero)))
    have u := Nat.mul_pos l.positive (show 0 < t+2 by omega)
    have m := Nat.mul_pos r.positive (show 0 < t+2 by omega)
    unfold treeBill; rw [List.length_append,Nat.add_mul]; omega

def logBill (n k t : Nat) := n*(t+2)*k+1

theorem visitLogRun (two : 2 ≤ b.cap) (ok : Bank F h xs T k)
    (next : Children b cmp F h t) :
    Visits b cmp (logBill xs.length k t) (visitLog F T k) := by
  have one : 1 ≤ b.cap := by omega
  induction k with
  | zero =>
    have e := Work.same b (prepareBody cmp) (visitLog F T 0)
    exact visitAll one (e.R.R.atom Work.zero)
  | succ k ih =>
    obtain ⟨ys,s,r⟩ := ok k (Nat.lt_succ_self _)
    have e := Work.same b (prepareBody cmp) (visitLog F T (k+1))
    have here := ((Work.lit two).fork (e.R.L.fork e.R.R.L)).use
      (Work.again (visitCutRun two r next))
    have tail := ((Work.lit one).fork (e.R.L.fork e.R.R.R)).use
      (Work.again (ih (fun i l => ok i (by omega))))
    apply Work.weaken (visitAll one (e.R.R.node ((here.fork tail).seq Work.zero)))
    have m := Nat.mul_pos r.positive (show 0 < t+2 by omega)
    have l := Nat.mul_le_mul_right (t+2) s.size
    unfold logBill treeBill; rw [Nat.mul_succ _ k]; omega

def baseRate (F : Features α) (H j : Nat) :=
  bankUnits H j*F.count + (objectBill F j + tableRate F H j) + 2*F.count + 8

def perObject (F : Features α) (H j r : Nat) := baseRate F H j * (F.count+1)^r

theorem baseRate_le (F : Features α) (H j r : Nat) : baseRate F H j ≤ perObject F H j r :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem noSplit (F : Features α) (H j r : Nat) (pos : 0 < n) :
    1 ≤ n*perObject F H j r := by
  have a := baseRate_le F H j r
  unfold baseRate at a
  exact Nat.mul_pos pos (by omega)

theorem stageCost {H : Nat} (le : h ≤ H) (pos : 0 < n) :
    bankBill h j n F.count + 1 +
      (n*((objectBill F j + tableRate F H j)+1)+1 + logBill n F.count (perObject F H j r) + 0) + 1 ≤
      n*perObject F H j (r+1) := by
  have u : bankUnits h j ≤ bankUnits H j := by
    have l := Nat.mul_le_mul_left (2*j+8) (show h+1 ≤ H+1 by omega)
    have a := Nat.mul_le_mul_left 8 (show h+1 ≤ H+1 by omega)
    unfold bankUnits; omega
  have up := Nat.mul_le_mul_left n (Nat.mul_le_mul_right F.count u)
  have bal := Nat.mul_le_mul_left n (baseRate_le F H j r)
  have step : perObject F H j (r+1) =
      perObject F H j r*F.count+perObject F H j r := by
    unfold perObject; rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_succ]
  rw [step,Nat.mul_add n (_ * F.count)]
  unfold bankBill logBill
  rw [Nat.mul_assoc n (bankUnits h j),Nat.mul_assoc n (perObject F H j r + 2),
    Nat.add_mul (perObject F H j r),Nat.mul_add n (_ * F.count) (2*F.count),
    Nat.mul_succ n ((objectBill F j + tableRate F H j))]
  unfold baseRate at bal
  rw [Nat.mul_add n _ 8,Nat.mul_add n _ (2*F.count),Nat.mul_add n _ ((objectBill F j + tableRate F H j))] at bal
  omega

theorem stateSmall {H : Nat} (pos : 0 < xs.length) (small : xs.length ≤ 1) :
    Visits b cmp (xs.length*perObject F H j r) (state F xs) := by
  match xs with
  | [] => contradiction
  | [x] =>
    have e := Work.same b (prepareBody cmp) (state F [x])
    exact Work.weaken (Work.enter (e.L.iszero (e.R.R.R.atom Work.zero))) (noSplit F H j r pos)
  | _::_::_ => simp at small

theorem stateRun {H : Nat} (f : Feasible b cmp F j) (space : F.ceiling ≤ b.cap) (le : h ≤ H) (limit : h ≤ F.scale*r)
    (pos : 0 < xs.length) (sz : xs.length ≤ width h) :
    Visits b cmp (xs.length*perObject F H j r) (state F xs) := by
  induction r generalizing h xs with
  | zero =>
    have eq : h = 0 := by omega
    subst h
    exact stateSmall pos sz
  | succ r ih =>
    match xs with
    | [] => contradiction
    | [x] => exact stateSmall pos (Nat.le_refl 1)
    | x::y::zs =>
      let all := x::y::zs
      let P := prepareBody cmp
      have next : Children b cmp F h (perObject F H j r) := by
        intro ys py sy
        rw [Nat.mul_succ] at limit
        exact ih (by omega) (by omega) py sy
      obtain ⟨T,a,w⟩ := buildBankRun f sz pos (buildBank cmp)
      have s := Work.same b P (state F all)
      have t := Work.same b P (V.pair (F.table T) (state F all))
      have setup := s.R.use (Work.enter w)
      have paired := (allPairsRun f a (Nat.le_trans sz (width_mono le)) pos space P).1
      have jobs := (packetsRun f a P).fork paired
      have bound : (all.length * (objectBill F j + 1) + 1) +
          all.length * tableRate F H j ≤ all.length * (objectBill F j + tableRate F H j + 1)+1 := by
        simp only [Nat.mul_add]; omega
      have records := (t.L.fork t.R.R.R).use (jobs.weaken bound)
      have more := ((Work.lit f.one).fork t.L).use (Work.again (visitLogRun f.two a next))
      have whole := setup.keep ((records.fork more).seq Work.zero)
      exact Work.weaken (Work.enter (s.L.iszero (s.R.R.R.node whole))) (stageCost le pos)

theorem visitCutCached (two : 2 ≤ b.cap) (path : Below ys X)
    (hot : Cached b arg (prepare cmp) (visitCut F X)) :
    Cached b arg (prepare cmp) (state F ys) := by
  have one : 1 ≤ b.cap := by omega
  induction path with
  | hit =>
    have e := Work.same b (prepareBody cmp) (visitCut F (.leaf ys))
    have a := (hot.body.yes e.L (Nat.succ_ne_zero _)).yes (e.L.minus (Work.lit one)) Nat.one_ne_zero
    have z := a.no (e.R.R.L.seq (Work.op .isPair)) rfl
    exact (z.after (Work.zero.fork (e.R.L.fork e.R.R.R))).unroll
  | @left w x l r _ ih =>
    have e := Work.same b (prepareBody cmp) (visitCut F (.split w x l r))
    have a := (hot.body.yes e.L (Nat.succ_ne_zero _)).yes (e.L.minus (Work.lit one)) Nat.one_ne_zero
    have z := (a.node e.R.R.L).before.fork.1
    exact ih (z.after ((Work.lit two).fork (e.R.L.fork e.R.R.L.L))).unroll
  | @right w x l r _ ih =>
    have e := Work.same b (prepareBody cmp) (visitCut F (.split w x l r))
    have a := (hot.body.yes e.L (Nat.succ_ne_zero _)).yes (e.L.minus (Work.lit one)) Nat.one_ne_zero
    have z := (a.node e.R.R.L).before.fork.2
    exact ih (z.after ((Work.lit two).fork (e.R.L.fork e.R.R.L.R))).unroll

theorem visitLogCached (two : 2 ≤ b.cap) (hi : i < k)
    (hot : Cached b arg (prepare cmp) (visitLog F T k)) :
    Cached b arg (prepare cmp) (visitCut F (T i)) := by
  have one : 1 ≤ b.cap := by omega
  induction k with
  | zero => contradiction
  | succ k ih =>
    have e := Work.same b (prepareBody cmp) (visitLog F T (k+1))
    have a := (hot.body.yes e.L Nat.one_ne_zero).no (e.L.minus (Work.lit one)) rfl
    obtain ⟨l,r⟩ := (a.node e.R.R).before.fork
    by_cases small : i < k
    · exact ih small (r.after ((Work.lit one).fork (e.R.L.fork e.R.R.R))).unroll
    have eq : i = k := by omega
    subst i
    exact (l.after ((Work.lit two).fork (e.R.L.fork e.R.R.L))).unroll

structure Prepared (b : Budget) (cmp : Code) (F : Features α) (h : Nat) (xs : List α)
    (T : Nat → Cuts α) : Prop where
  bank : Bank F h xs T F.count
  openBank : ∀ p, Wire b p (.fn (buildBank cmp)) (F.request xs) (F.table T)
  fast : ∀ x ∈ xs, FastRead b cmp F T x
  answers : Separated F xs → Settled b F T xs
  child : ∀ i, i < F.count → ∀ ys, Below ys (T i) → Cached b arg (prepare cmp) (state F ys)

theorem stateCached {c : Budget} (f : Feasible b cmp F j) (space : F.ceiling ≤ b.cap) (eq : c.cap = b.cap)
    (sz : xs.length ≤ width h) (pos : 2 ≤ xs.length)
    (hot : Cached c p (prepare cmp) (state F xs)) :
    ∃ T, Prepared c cmp F h xs T := by
  match xs with
  | [] => contradiction
  | [_] => contradiction
  | x::y::zs =>
    let all := x::y::zs
    let P := prepareBody cmp
    have two : 2 ≤ c.cap := by rw [eq]; exact f.two
    have one : 1 ≤ c.cap := by omega
    obtain ⟨T,a,w⟩ := buildBankRun f sz (by omega) (buildBank cmp)
    have s := Work.same c P (state F all)
    have t := Work.same c P (V.pair (F.table T) (state F all))
    have before := ((hot.body.no s.L rfl).node s.R.R.R)
    have h := before.before.fork.1.after s.R
    have table := h.result (Work.enter w) eq
    have rest := (before.after ((s.R.use table).fork s)).before.fork
    have records := (rest.1.after (t.L.fork t.R.R.R)).fork
    have next := (rest.2.after ((Work.lit one).fork t.L)).unroll
    refine ⟨T,a,fun _ => table.reframe,fun _ m => packetsCached f a eq records.1 m,
      (allPairsRun f a sz (by omega) space _).2 c eq records.2,?_⟩
    intro i hi ys path
    exact visitCutCached two path (visitLogCached (k := F.count) two hi next)

end RangeLIS.Blocks

/-!
A whole threshold search with shared partial ranks. Progress is measured
by the sum of the remaining packet count and the collision allowance.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {F : Features α} {xs : List α} {x y : α} {T : Nat → Cuts α}
  {b c : Budget} {cmp p : Code} {h i j a z r l t u : Nat} {v : V}

def Threshold (F : Features α) (x y : α) (u : Nat) :=
  ∀ i, 0 < i → i < F.count →
    (u < i ∧ F.key i x < F.key i y) ∨ (i ≤ u ∧ F.key i y < F.key i x)

theorem Threshold.ne (th : Threshold F x y u) (ip : 0 < i) (lt : i < F.count) :
    F.key i x ≠ F.key i y := by
  intro eq
  rcases th i ip lt with k|k
  · exact List.not_le.mpr k.2 (eq ▸ List.le_refl _)
  · exact List.not_le.mpr k.2 (eq ▸ List.le_refl _)

theorem Bank.decisions (s : Bank F h xs T F.count) (th : Threshold F x y u) :
    Decisions F.count u (F.codes T x) (F.codes T y) := by
  intro i ip lt
  unfold Features.codes
  rcases th i ip lt with ⟨a,d⟩|⟨a,d⟩
  · exact ⟨fun _ => a,fun l => False.elim (Nat.not_lt.mpr (s.mono lt d) l)⟩
  · exact ⟨fun l => False.elim (Nat.not_lt.mpr (s.mono lt d) l),fun _ => a⟩

theorem Balanced.subset {xs ys : List α} {d : Nat} {T : Cuts α}
    (s : Balanced d h xs T) (p : Below ys T) : ys ⊆ xs := by
  induction s with
  | leaf => cases p; exact List.Subset.refl _
  | split _ _ a b =>
    intro x m
    cases p with
    | left l => exact List.mem_append.mpr (.inl (a l m))
    | right w => exact List.mem_append.mpr (.inr (b w m))

theorem twoMembers (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    2 ≤ xs.length := by
  match xs with
  | [] => contradiction
  | [a] => exact False.elim (ne ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm))
  | _::_::_ => simp

def searchInput (F : Features α) (xs : List α) (x y : α) (a z : Nat) : V :=
  .pair (.pair (F.request xs) (.pair (F.name x) (F.name y))) (.pair (.num a) (.num z))

def askPackets (cmp : Code) :=
  let invoke := fun obj =>
    let bounds := arg.L.L.R.R.fork arg.R.R
    ((arg.L.fork obj).fork bounds).seq (.fn (packetBody cmp))
  let both := (invoke arg.R.L.R.L).fork (invoke arg.R.L.R.R)
  (both.fork arg.R.R).seq (.fn narrowBody)

def proceed (cmp : Code) :=
  let narrow := (arg.R.R.L.fork arg.L).seq .again
  let names := arg.R.R.L.R
  let recode := ((arg.R.L.fork names.L).fork arg.L).seq (.fn (readBody cmp))
  let sub := arg.R.L.L.fork recode.R
  let change := ((sub.fork names).fork arg.R.R.R).seq .again
  Code.test arg.L.tag narrow change

def searchBody (cmp : Code) :=
  let step := (arg.L.L.seq (.fn (buildBank cmp))).keep ((askPackets cmp).keep (proceed cmp))
  Code.test (arg.R.L.less arg.R.R) step arg.R.L

def search (cmp : Code) := Code.fn (searchBody cmp)

def afterBank (F : Features α) (T : Nat → Cuts α) (xs : List α) (x y : α) (a z : Nat) :=
  V.pair (F.table T) (searchInput F xs x y a z)

theorem Prepared.jump (ready : Prepared c cmp F h xs T) (sep : Separated F xs) (flag : flagged F y)
    (hx : x ∈ xs) (hy : y ∈ xs) (th : Threshold F x y u)
    (hi : u < F.count) (full : F.levels ≤ F.depth)
    (p : Code) :
    ∃ v, Step F.count u 0 (F.codes T x) (F.codes T y) v ∧
      Wire c p (askPackets cmp) (afterBank F T xs x y 0 (F.count-1)) v := by
  have ha : 0 < F.count := width_pos _
  have e := Work.same c p (afterBank F T xs x y 0 (F.count-1))
  have data := e.L.L.R.R.fork e.R.R
  have t := ((e.L.fork e.R.L.R.L).fork data).use ((ready.fast x hx).packet _ ha _ F.last p)
  have w := ((e.L.fork e.R.L.R.R).fork data).use ((ready.fast y hy).packet _ ha _ F.last p)
  have n := ready.answers sep x hx y hy flag p
  have span : F.count-1 < 0 + width F.levels := by rw [Nat.zero_add]; exact F.last
  have r := stepRun (ready.bank.decisions th) (Nat.zero_le u)
    (show u ≤ F.count-1 by omega) F.last span F.depth
  rw [Nat.sub_eq_zero_of_le full] at r
  exact ⟨_,r,((t.fork w).fork e.R.R).use n⟩

theorem retain {q w : Code} {Y Z : V} (g : Wire b p q v Y)
    (k : Work b p w (.pair Y v) Z i) : Work b p (q.keep w) v Z i := by
  simpa only [Nat.zero_add] using g.keep k

theorem searchRun {h r : Nat} {xs : List α}
    (f : Feasible b cmp F j) (eq : c.cap = b.cap) (space : F.ceiling ≤ b.cap)
    (th : Threshold F x y u) (ne : x ≠ y) (hx : x ∈ xs) (hy : y ∈ xs)
    (sep : Separated F xs) (flag : flagged F y)
    (sz : xs.length ≤ width h) (rl : h ≤ F.scale*r)
    (hi : u < F.count) (full : F.levels ≤ F.depth)
    (hot : Cached c arg (prepare cmp) (state F xs)) (p : Code) :
    Work c p (search cmp) (searchInput F xs x y 0 (F.count-1)) (.num u) (r+2) := by
  let P := searchBody cmp
  have e := Work.same c P (searchInput F xs x y 0 (F.count-1))
  by_cases az : 0 < F.count-1
  · have size := twoMembers hx hy ne
    obtain ⟨T,s⟩ := stateCached f space eq sz size hot
    obtain ⟨w,out,run⟩ := s.jump sep flag hx hy th hi full P
    have start := e.L.L.use (s.openBank P)
    apply Work.enter
    apply e.R.L.lt e.R.R az
    apply retain start
    apply retain run
    cases out with
    | @clash i ip lt tie =>
      obtain ⟨path,hx',hy'⟩ := s.bank.resume hx hy lt (th.ne ip lt) tie
      obtain ⟨_,perm,bal⟩ := s.bank i lt
      have sz' := (bal.size path).2
      have hot' := s.child i lt _ path
      have sub := sep.sub (fun _ m => perm.subset (bal.subset path m))
      cases r with
      | zero =>
        have : h = 0 := by omega
        subst h; simp at sz; omega
      | succ r =>
        rw [Nat.mul_succ] at rl
        have recStep := searchRun (r := r) f eq space th ne hx' hy' sub flag sz' (by omega)
          hi full hot' p
        have k := Work.same c P (V.pair (.num i) (afterBank F T xs x y 0 (F.count-1)))
        have q := k.R.R.L.R
        have lookup := ((k.R.L.fork q.L).fork k.L).use ((s.fast x hx).read i lt P)
        have sub := k.R.L.L.fork lookup.R
        have call := ((sub.fork q).fork k.R.R.R).use recStep.again
        exact Work.weaken (k.L.atom call) (by omega)
    | @next a' z' l' r' end' span' =>
      rw [show width 0 = 1 from rfl] at span'
      have ea : a' = u := by omega
      have ez : z' = u := by omega
      subst a' z'
      have d := Work.same c P (searchInput F xs x y u u)
      have recStep : Work c p (search cmp) (searchInput F xs x y u u) (.num u) 1 :=
        Work.enter (d.R.L.ge d.R.R (Nat.le_refl _) d.R.L)
      have k := Work.same c P (V.pair (.pair (.num u) (.num u)) (afterBank F T xs x y 0 (F.count-1)))
      exact Work.weaken (k.L.node ((k.R.R.L.fork k.L).use recStep.again)) (by omega)
  have h0 : u = 0 := by omega
  subst u
  exact Work.weaken (Work.enter (e.R.L.ge e.R.R (by omega) e.R.L)) (by omega)
termination_by r

def startSearch (cmp : Code) :=
  let z := arg.L.L.L.R.minus (lit 1)
  (arg.fork ((lit 0).fork z)).seq (search cmp)

def prepSearch (cmp : Code) :=
  let start := ((lit 0).fork arg).seq (prepare cmp)
  Code.test arg.R.tag start (lit 0)

def searchAsk (F : Features α) (xs : List α) (x y : α) :=
  V.pair (F.request xs) (.pair (F.name x) (F.name y))

def Available (b : Budget) (cmp : Code) (F : Features α) (xs : List α) (d : Nat) :=
  ∀ x ∈ xs, ∀ y ∈ xs, flagged F y → x ≠ y → ∀ u, u < F.count → Threshold F x y u → ∀ p,
    Work b p (startSearch cmp) (searchAsk F xs x y) (.num u) d

def searchBill (F : Features α) (n H j r : Nat) :=
  n*perObject F H j r

theorem prepSearchRun {H : Nat} (f : Feasible b cmp F j) (sz : xs.length ≤ width H)
    (space : F.ceiling ≤ b.cap) (sep : Separated F xs)
    (rl : H ≤ F.scale*r) (full : F.levels ≤ F.depth) (p : Code) :
    Work b p (prepSearch cmp) (F.request xs) (.num 0) (searchBill F xs.length H j r) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c p (prepSearch cmp) (F.request xs) →
      Available c cmp F xs (r+2) := by
  have e := Work.same b p (F.request xs)
  match xs with
  | [] =>
    exact ⟨(e.R.atom Work.zero).weaken (Nat.zero_le _),fun _ _ _ _ h => by contradiction⟩
  | a::as =>
    have start := stateRun f space (Nat.le_refl H) rl (by simp) sz
    have run := (Work.zero.fork e).use (Work.reframe (r := p) start)
    refine ⟨e.R.node run,?_⟩
    intro c eq hot x hx y hy flag ne u hu th q
    have l := Work.same c p (F.request (a::as))
    have s := hot.node l.R
    have ready := s.after (Work.zero.fork l)
    have warmed : Cached c arg (prepare cmp) (state F (a::as)) := by
      obtain ⟨v,r⟩ := ready
      exact ⟨_,r.reframe⟩
    have small := searchRun f eq space th ne hx hy sep flag sz rl hu full warmed q
    have w := Work.same c q (searchAsk F (a::as) x y)
    have one := Work.lit (f := q) (x := searchAsk F (a::as) x y)
      (show 1 ≤ c.cap by rw [eq]; exact f.one)
    exact (w.fork (Work.zero.fork (w.L.L.L.R.minus one))).use small

end RangeLIS.Blocks

/-!
Partial-rank features for a window crop. Compare from an offset to the
right endpoint of the fragment. A final tag breaks ties across the two sides.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H i j h d k : Nat} {a c l r : List Nat} {f g : Curve} {b : Budget}

theorem consLT : i::a < j::c ↔ i < j ∨ (i = j ∧ a < c) := by
  constructor
  · intro h
    cases h with
    | rel m => exact .inl m
    | cons m => exact .inr ⟨rfl,m⟩
  · rintro (m|⟨rfl,m⟩)
    · exact List.Lex.rel m
    · exact List.Lex.cons m

theorem appendLT (len : a.length = c.length) :
    a++l < c++r ↔ a < c ∨ (a = c ∧ l < r) := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp
    | cons => simp at len
  | cons x xs ih =>
    cases c with
    | nil => simp at len
    | cons y ys =>
      have m := ih (c := ys) (by simpa using len)
      simp only [List.cons_append,consLT,List.cons.injEq,m]
      grind

theorem jumpsLen (f : Curve) (i d : Nat) : (jumps f i d).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [jumps,List.length_cons,ih]

structure Token (H : Nat) where
  height : Nat
  start : Nat
  curve : Curve
  side : Nat
  dim : height ≤ H
  small : start ≤ width height
  up : Up curve

namespace Token

def letters (x : Token H) := slice x.curve x.start (width x.height)

def key (x : Token H) :=
  width x.height :: x.start :: (x.letters ++ [x.side])

def name (x : Token H) : V :=
  .pair (.pair (.num (width x.height)) (.num x.start))
    (.pair (tab x.height 0 x.curve) (.num x.side))

variable {x y : Token H}

theorem before (sz : width x.height ≠ width y.height) :
    x.key < y.key ↔ width x.height < width y.height := by
  rw [key,key,consLT]; simp only [sz,false_and,or_false]

theorem sameSize (sz : x.height = y.height) (ne : x.start ≠ y.start) :
    x.key < y.key ↔ x.start < y.start := by
  rw [key,key,sz,consLT,consLT]
  simp [ne]

theorem tie (sz : x.height = y.height) (eq : x.start = y.start) :
    x.key < y.key ↔ x.letters < y.letters ∨ (x.letters = y.letters ∧ x.side < y.side) := by
  have len : x.letters.length = y.letters.length := by
    simp only [letters,slice,jumpsLen,sz,eq]
  rw [key,key,sz,eq,consLT,consLT,appendLT len,consLT]
  simp

end Token

def onTie :=
  let tags := arg.R.L.R.R.less arg.R.R.R.R
  Code.test arg.L.tag arg.L.L tags

def tokenCmp :=
  let x := arg.L
  let y := arg.R
  let cmp := ((x.R.L.fork y.R.L).fork (x.L.R.fork x.L.L)).seq jumpScanCode
  let same := Code.test (x.L.R.equal y.L.R) (cmp.keep onTie) (x.L.R.less y.L.R)
  Code.test (x.L.L.equal y.L.L) same (x.L.L.less y.L.L)

def tokenCost (H : Nat) := 4*H+1

theorem tokenJump (hp : 2 ≤ b.cap) (x y : Token H)
    (sz : x.height = y.height) (eq : x.start = y.start) (p : Code) :
    ∃ v, (v.left.read ≠ 0 ↔ x.letters < y.letters) ∧ (v = V.num 0 ↔ x.letters = y.letters) ∧
      (v = V.num 0 ∨ ∃ i, v = flagV i) ∧
      Work b p jumpScanCode
        (.pair (.pair (tab x.height 0 x.curve) (tab y.height 0 y.curve))
          (.pair (.num x.start) (.num (width x.height)))) v (tokenCost H) := by
  obtain ⟨v,a,w⟩ := jump_scan_work hp x.up y.up x.small 0 p
  rw [Nat.zero_add,Nat.zero_add] at a
  have lt := flag_less x.up y.up a
  have t := jumped_slice x.up y.up a x.small
  refine ⟨v,?_,?_,?_,?_⟩
  · unfold Token.letters; rw [←sz,←eq]; exact lt
  · unfold Token.letters; rw [←sz,←eq]; exact t
  · cases a with
    | flat => exact .inl rfl
    | diff => exact .inr ⟨_,rfl⟩
  · rw [←sz]
    exact w.weaken (Nat.le_trans (scan_upper ..) (by unfold tokenCost; have := x.dim; omega))

theorem width_lt (lt : i < j) : width i < width j := by
  have m := width_mono (show i+1 ≤ j from lt)
  rw [width_next] at m
  have := width_pos i; omega

theorem width_inj (eq : width i = width j) : i = j :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun t => (Nat.ne_of_lt (width_lt t)) eq.symm))
    (Nat.le_of_not_lt (fun t => (Nat.ne_of_lt (width_lt t)) eq))

theorem tokenRun (hp : 2 ≤ b.cap) (x y : Token H) (p : Code) :
    Tests b p tokenCmp (.pair x.name y.name) (x.key < y.key) (tokenCost H) := by
  let v := V.pair x.name y.name
  have w := Work.same b p v
  have s := w.L
  have t := w.R
  by_cases sz : width x.height = width y.height
  · have wh := width_inj sz
    by_cases eq : x.start = y.start
    · obtain ⟨z,le,e,shape,run⟩ := tokenJump hp x y wh eq p
      have step := ((s.R.L.fork t.R.L).fork (s.L.R.fork s.L.L)).use run
      have g := Work.same b p (V.pair z v)
      rw [Token.tie wh eq]
      rcases shape with h|⟨j,h⟩
      · subst z
        have key := e.mp rfl
        rw [key,show (y.letters < y.letters) = False by simp,eq_self,true_and,false_or]
        obtain ⟨i,k,l⟩ := g.R.L.R.R.testLT g.R.R.R.R
        exact ⟨i,k,s.L.L.equal t.L.L (congrArg V.num sz)
          (s.L.R.equal t.L.R (congrArg V.num eq) (step.keep (g.L.atom l)))⟩
      · subst z
        have ne : x.letters ≠ y.letters := fun h => by have := e.mpr h; contradiction
        simp only [ne,false_and,or_false]
        exact ⟨j,le,s.L.L.equal t.L.L (congrArg V.num sz)
          (s.L.R.equal t.L.R (congrArg V.num eq) (step.keep (g.L.node g.L.L)))⟩
    rw [Token.sameSize wh eq]
    obtain ⟨i,h,r⟩ := s.L.R.testLT t.L.R
    exact ⟨_,h,s.L.L.equal t.L.L (congrArg V.num sz)
      (s.L.R.different t.L.R (fun bad => eq (V.num.inj bad)) (r.weaken (Nat.zero_le _)))⟩
  rw [Token.before sz]
  obtain ⟨i,h,r⟩ := s.L.L.testLT t.L.L
  exact ⟨_,h,s.L.L.different t.L.L (fun bad => sz (V.num.inj bad)) (r.weaken (Nat.zero_le _))⟩

abbrev Panel (H : Nat) := Nat → Token H

def panelName (n : Nat) (x : Panel H) := line Token.name (items x n)

def panels (H D m d : Nat) : Features (Panel H) where
  key i x := (x i).key
  name := panelName (width D)
  ctx := .num (width D)
  levels := D
  scale := m
  depth := d

theorem itemsNext {α : Type} (g : Nat → α) (k : Nat) :
    items g (k+1) = g k :: items g k := by simp [items,List.range_succ]

theorem panelRead (one : 1 ≤ b.cap) (x : Panel H) (hi : i < k) (p : Code) :
    Work b p (.fn itemBody) (.pair (.pair (.num i) (.num k)) (panelName k x)) (x i).name k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    unfold panelName
    rw [itemsNext]
    have e := Work.same b itemBody
      (V.pair (.pair (.num i) (.num (k+1))) (.pair (x k).name (panelName k x)))
    have prev := e.L.R.minus (Work.lit one)
    by_cases lt : i < k
    · have next := ((e.L.L.fork prev).fork e.R.R).use (ih lt).again
      exact Work.enter (e.L.L.lt prev lt next)
    have e' : i = k := by omega
    subst i
    exact Work.weaken (Work.enter (e.L.L.ge prev (Nat.le_refl _) e.R.L)) (by omega)

def panelCmp :=
  let find := fun x => ((arg.L.R.fork arg.L.L).fork x).seq (.fn itemBody)
  ((find arg.R.L).fork (find arg.R.R)).seq tokenCmp

def panelCost (H D : Nat) := width D + width D + tokenCost H

variable {D m : Nat}

theorem panelFeasible (cap : width D ≤ b.cap) (fits : width (m+1) ≤ b.cap)
    (mp : 0 < m) (dp : 0 < d) :
    Feasible b panelCmp (panels H D m d) (panelCost H D) := by
  have two : 2 ≤ b.cap := Nat.le_trans (width_mono (show 1 ≤ m+1 by omega)) fits
  refine ⟨cap,fits,mp,dp,?_⟩
  intro i hi x y p
  have w := Work.same b p (V.pair (.pair (.num (width D)) (.num i))
    (.pair (panelName (width D) x) (panelName (width D) y)))
  have one : 1 ≤ b.cap := by omega
  have a := w.L.R.fork w.L.L
  have r := (a.fork w.R.L).use (panelRead one x hi p)
  have s := (a.fork w.R.R).use (panelRead one y hi p)
  obtain ⟨j,z,t⟩ := tokenRun two (x i) (y i) p
  exact ⟨_,z,(r.fork s).seq t⟩

end RangeLIS.Blocks
