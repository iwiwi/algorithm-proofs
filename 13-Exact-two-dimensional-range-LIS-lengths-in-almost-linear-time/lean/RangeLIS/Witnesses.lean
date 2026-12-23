module

public import RangeLIS.Fringes

@[expose] public section

/-!
Listing witnesses from left guides and bounding their additional right labels.
-/

namespace RangeLIS.Fast
open Code

/-! Walk a single guide. Return its endpoints and the list of all
present stamps. Pay for fast fringe access to every subtree. -/

def savedStamp : Code :=
  let W := arg.L.R.R.L
  (lit 0).fork (.test W.tag (W.R.fork (lit 0)) (lit 0))

def combineStamps : Code :=
  let join := fun (a b : Code) => (a.fork b).seq joinCode
  (join arg.L.L arg.R.L).fork (join arg.L.R arg.R.R)

def bothStamps : Code :=
  let kids := arg.L.R.L
  let go := fun (v : Code) => (v.fork arg.R).seq .again
  ((go kids.L).fork (go kids.R)).seq combineStamps

def listStamps : Code := Code.test arg.L.R.L.tag bothStamps savedStamp

def addTimes : Code :=
  let when := arg.R.L.L
  (when.L.fork (when.R.fork arg.L.L)).fork arg.L.R

def recordStamps : Code := listStamps.keep addTimes

def harvestBody : Code :=
  let store := (arg.R.fork arg.L.L).seq seedCells
  recordStamps.keep ((store.fork arg.L).seq arg.R)

def harvest := Code.fn harvestBody

def harvestUnit (H u K : Nat) :=
  seedSteps H u K (2*branches K) + (2*branches K + width K + 2) + 1

def harvestSteps (H u K k : Nat) := branches k * harvestUnit H u K

def cards (H : Nat) (es : List Nat) (fs : List Curve) := V.pair (line V.num es) (line (surface H) fs)

def FromStamp (G : RightField) (H : Nat) (f : Curve) :=
  ∃ x y, x < width H ∧ y ≤ width H ∧ f = G x y

def Supports (H : Nat) (fs : List Curve) (W : V) :=
  ∀ i g, W = beacon H i g → Holds H fs g

inductive Stocked (b : Budget) (H u : Nat) (fs : List Curve) : V → Prop
  | tip {i j W T} : QuickFringe b H u (board i j (.num 0) (.pair W T)) →
      Supports H fs W → Stocked b H u fs (board i j (.num 0) (.pair W T))
  | fork {i j L R} : QuickFringe b H u (board i j (.pair L R) (.num 0)) →
      Stocked b H u fs L → Stocked b H u fs R → Stocked b H u fs (board i j (.pair L R) (.num 0))

variable {b c : Budget} {H u K k a r d s i j : Nat} {xs ys : List Nat}
  {fs gs : List Curve} {W T L R : V} {p : Code} {G : RightField}

theorem Stocked.fringe (t : Stocked b H u fs T) : QuickFringe b H u T := by
  cases t with
  | tip r _ | fork r _ _ => exact r

theorem Holds.more (t : Holds H fs f) (sub : fs ⊆ gs) : Holds H gs f := by
  obtain ⟨g,m,e⟩ := t
  exact ⟨g,sub m,e⟩

theorem Stocked.more (t : Stocked b H u fs T) (sub : fs ⊆ gs) : Stocked b H u gs T := by
  induction t with
  | tip z supp => exact .tip z (fun i g eq => (supp i g eq).more sub)
  | fork z _ _ a r => exact .fork z a r

theorem branches_mono (le : k ≤ K) : branches k ≤ branches K :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (width_mono le)) _

theorem branches_pos (k : Nat) : 1 ≤ branches k := by
  have := width_pos k; unfold branches; omega

theorem Outline.length (o : Outline k T xs) : xs.length ≤ 2*branches k := by
  induction o with
  | @tip k _ _ _ _ => have := branches_pos k; simp only [List.length_cons,List.length_nil]; omega
  | @fork k _ _ _ _ _ _ _ _ l r =>
    rw [List.length_cons,List.length_cons,List.length_append,branches_next]
    omega

theorem seedBound (le : k ≤ K) (o : Outline k T xs) :
    seedSteps H u k xs.length ≤ seedSteps H u K (2*branches K) := by
  have size := Nat.le_trans o.length (Nat.mul_le_mul_left 2 (branches_mono le))
  unfold seedSteps plantSteps lineSteps
  repeat' first | exact Nat.le_refl _ | exact le | exact size | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem savedRun (z : Captured G H W) (i j u : Nat) (T : V) (b : Budget) (p : Code) :
    ∃ fs, fs.length ≤ 1 ∧ (∀ g ∈ fs, FromStamp G H g) ∧ Supports H fs W ∧
    Wire b p savedStamp (seed (board i j (.num 0) (.pair W T)) H u) (cards H [] fs) := by
  rcases z with rfl|⟨x,y,t,hx,hy,rfl⟩
  · have e := Work.same b p (seed (board i j (.num 0) (.pair (.num 0) T)) H u)
    exact ⟨[],by simp,by simp,by intro i g eq; contradiction,
      Work.zero.fork (e.L.R.R.L.atom Work.zero)⟩
  · have e := Work.same b p (seed (board i j (.num 0) (.pair (beacon H t (G x y)) T)) H u)
    refine ⟨[G x y],Nat.le_refl _,?_,?_,Work.zero.fork (e.L.R.R.L.node (e.L.R.R.L.R.fork Work.zero))⟩
    · intro g m
      rw [List.mem_singleton.mp m]
      exact ⟨x,y,hx,hy,rfl⟩
    · intro i g eq
      exact ⟨_,List.mem_cons_self ..,(V.pair.inj eq).2⟩

theorem storeRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (o : Outline k T xs)
    (u : Nat) (fs : List Curve) :
    Work b harvestBody (((arg.R.fork arg.L.L).seq seedCells).fork arg.L |>.seq arg.R)
      (.pair (cards H xs fs) (seed T H u)) (cards H xs fs) (seedSteps H u k xs.length) := by
  have e := Work.same b harvestBody (.pair (cards H xs fs) (seed T H u))
  have w := (e.R.fork e.L.L).use (seedRun hp cap o u harvestBody)
  exact (w.fork e.L).seq (Work.same b harvestBody (.pair (.num 0) (cards H xs fs))).R

theorem storeHot (pos : 0 < u) (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (o : Outline k T xs) (eq : c.cap = b.cap)
    (readback : Work b harvestBody recordStamps (seed T H u) (cards H xs fs) d)
    (call : Cached c p harvest (seed T H u)) : QuickFringe c H u T := by
  have cold := (recover call.body (readback.fork (Work.same ..)) eq).before.fork.1
  have e := Work.same c harvestBody (.pair (cards H xs fs) (seed T H u))
  exact quickFringe pos (by omega) (by omega) o (cold.after (e.R.fork e.L.L))

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {b c : Budget} {H u K k l r d s i j : Nat} {xs ys : List Nat}
  {fs gs : List Curve} {W T L R : V} {p : Code} {G : RightField} {P : FieldOfScores}

theorem harvestTip (le : k ≤ K) (z : Outline k T xs) :
    0+0 + seedSteps H u k xs.length + 1 ≤ harvestSteps H u K k := by
  have v := seedBound (H := H) (u := u) le z
  have := Nat.le_mul_of_pos_left (harvestUnit H u K) (branches_pos k)
  unfold harvestSteps harvestUnit at *
  omega

theorem harvestPair (le : k+1 ≤ K) (zl : Outline k L xs) (zr : Outline k R ys)
    (sz : fs.length ≤ width k) (i j : Nat) :
    harvestSteps H u K k + harvestSteps H u K k + (xs.length+1+(fs.length+1)) + 0 +
      seedSteps H u (k+1) (i::j::(xs++ys)).length + 1 ≤ harvestSteps H u K (k+1) := by
  have v := seedBound (H := H) (u := u) le (Outline.fork (i := i) (j := j) zl zr)
  have n := Nat.le_trans zl.length (Nat.mul_le_mul_left 2 (branches_mono (by omega : k ≤ K)))
  have m := Nat.le_trans sz (width_mono (by omega : k ≤ K))
  unfold harvestSteps
  rw [branches_next,Nat.succ_mul,Nat.add_mul]
  unfold harvestUnit
  omega

def Stamps (b : Budget) (H u K k : Nat) (G : RightField) (T : V) :=
  ∃ xs fs, Outline k T xs ∧ fs.length ≤ width k ∧ (∀ g ∈ fs, FromStamp G H g) ∧
    (∀ p, Work b p harvest (seed T H u) (cards H xs fs) (harvestSteps H u K k)) ∧
    ∀ c : Budget, c.cap = b.cap → ∀ p, Cached c p harvest (seed T H u) → Stocked c H u fs T

theorem appendRun (b : Budget) (H : Nat) (xs ys : List Nat) (fs gs : List Curve) :
    Work b harvestBody combineStamps (.pair (cards H xs fs) (cards H ys gs))
      (cards H (xs++ys) (fs++gs)) (xs.length+1+(fs.length+1)) := by
  have e := Work.same b harvestBody (.pair (cards H xs fs) (cards H ys gs))
  exact ((e.L.L.fork e.R.L).use (joinRun _ _ _ _)).fork ((e.L.R.fork e.R.R).use (joinRun _ _ _ _))

theorem addRun (b : Budget) (H u i j : Nat) (L R : V) (xs : List Nat) (fs : List Curve) :
    Wire b harvestBody addTimes (.pair (cards H xs fs) (seed (board i j L R) H u))
      (cards H (i::j::xs) fs) := by
  have v := Work.same b harvestBody (V.pair (cards H xs fs) (seed (board i j L R) H u))
  exact (v.R.L.L.L.fork (v.R.L.L.R.fork v.L.L)).fork v.L.R

theorem findStamps (pos : 0 < u) (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (z : Stitched P G l r H k d s W T) (le : k ≤ K) : Stamps b H u K k G T := by
  induction z with
  | @tip k d s A data W i j _ _ _ tag =>
    let T := board i j (.num 0) (.pair W A)
    obtain ⟨fs,sz,src,supp,hit⟩ := savedRun tag i j u A b harvestBody
    have t : Outline k T [i,j] := .tip
    have e := Work.same b harvestBody (seed T H u)
    have lists : Wire b harvestBody listStamps (seed T H u) (cards H [] fs) := e.L.R.L.atom hit
    have gen := lists.keep (addRun b H u i j _ _ [] fs)
    have job := gen.keep (storeRun hp cap t u fs)
    refine ⟨_,_,t,Nat.le_trans sz (width_pos _),src,?_,?_⟩
    · intro p
      exact (Work.enter job).weaken (harvestTip le t)
    intro c eq p hot
    exact .tip (storeHot pos hp cap t eq gen hot) supp
  | @fork k d s v A B L R i j _ _ _ il ir =>
    obtain ⟨xs,fs,left,fl,lf,lr,ls⟩ := il (by omega)
    obtain ⟨ys,gs,right,gl,rg,rr,rs⟩ := ir (by omega)
    let T := board i j (.pair L R) (.num 0)
    have t : Outline (k+1) T (i::j::(xs++ys)) := .fork left right
    have e := Work.same b harvestBody (seed T H u)
    have aa := (e.L.R.L.L.fork e.R).use (lr arg).again
    have cc := (e.L.R.L.R.fork e.R).use (rr arg).again
    have gen : Work b harvestBody recordStamps (seed T H u)
        (cards H (i::j::(xs++ys)) (fs++gs))
        (harvestSteps H u K k + harvestSteps H u K k + (xs.length+1+(fs.length+1)) + 0) :=
      (e.L.R.L.node (r := savedStamp) ((aa.fork cc).seq (appendRun b H xs ys fs gs))).keep
        (addRun b H u i j _ _ _ _)
    have job := gen.keep (storeRun hp cap t u (fs++gs))
    refine ⟨_,fs++gs,t,by rw [List.length_append,width_next]; omega,?_,?_,?_⟩
    · intro g m
      exact (List.mem_append.mp m).elim (lf g) (rg g)
    · intro p
      exact (Work.enter job).weaken (harvestPair le left right fl i j)
    intro c eq p hot
    have e' := Work.same c harvestBody (seed T H u)
    have calls := (hot.body.before.fork.1.before.fork.1.node e'.L.R.L).before.fork
    have l := ls c eq arg (calls.1.after (e'.L.R.L.L.fork e'.R)).unroll
    have r := rs c eq arg (calls.2.after (e'.L.R.L.R.fork e'.R)).unroll
    exact .fork (storeHot pos hp cap t eq gen hot) (l.more (List.subset_append_left ..))
      (r.more (List.subset_append_right ..))

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! A left profile is identified by both its absolute starting
position and its normalized jump string. -/

structure Slot (H d : Nat) where
  start : Nat
  curve : Curve
  up : Up curve
  bound : curve (width H) ≤ width H
  top : start + width d ≤ width H

variable {H d t : Nat} {b : Budget} {v : V} {x y : Slot H d}
  {xs ys : List (Slot H d)} {U : Pool}

def Slot.letters (x : Slot H d) : StripWord d (width H) :=
  ⟨shifted x.curve x.start,shifted_up x.up _,by
    have m := Nat.le_trans (x.up _ _ x.top) x.bound
    simp only [mass,shifted,Nat.add_zero,Nat.zero_add]
    omega⟩

def Slot.name (x : Slot H d) := spanV d x.start x.curve

def absKeys (H d : Nat) : Keys (Slot H d) :=
  ⟨fun x => x.start :: slice x.letters.curve 0 (width d),Slot.name⟩

def absCmp : Code :=
  let a := arg.R.L.L.R
  let c := arg.R.R.L.R
  let both := arg.L.fork (arg.R.L.R.fork arg.R.R.R)
  .test (a.equal c) (both.seq orderCmp) (a.less c)

theorem Slot.tree (x : Slot H d) : x.letters.name = tab d x.start x.curve := by
  unfold StripWord.name letters
  simp only [tab_shift,Nat.add_zero]

theorem slotKey (x y : Slot H d) :
    x.name = y.name ↔ (absKeys H d).key x = (absKeys H d).key y := by
  have e := nameKey x.letters y.letters
  rw [Slot.tree,Slot.tree] at e
  simp only [Slot.name,spanV,V.pair.injEq,V.num.injEq,absKeys,List.cons.injEq,
    true_and,e,orderKeys]

theorem absCompare (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (d : Nat) :
    CanCompare b absCmp (orderCtx d 0 (width d)) (absKeys H d) (orderTime d) := by
  intro x y p
  have e := Work.same b p (V.pair (orderCtx d 0 (width d)) (.pair x.name y.name))
  by_cases eq : x.start = y.start
  · obtain ⟨i,lt,run⟩ := canOrder (Nat.zero_le _) (Nat.le_refl (width d)) hp cap x.letters y.letters p
    have q := e.L.fork ((e.R.L.R.out x.tree.symm).fork (e.R.R.R.out y.tree.symm))
    refine ⟨i,?_,e.R.L.L.R.equal e.R.R.L.R (congrArg V.num eq) (q.use run)⟩
    rw [lt]
    simp only [absKeys,orderKeys,eq,List.cons_lt_cons_iff]
    simp
  · obtain ⟨i,lt,run⟩ := e.R.L.L.R.testLT e.R.R.L.R
    have ne := mt V.num.inj eq
    refine ⟨i,?_,(e.R.L.L.R.different e.R.R.L.R ne run).weaken (Nat.zero_le _)⟩
    rw [lt]
    simp [absKeys,eq,List.cons_lt_cons_iff]

def Slot.active (x : Slot H d) : Bool := decide (mass d x.start x.curve ≠ 0)
def Slot.label (x : Slot H d) := lab d x.start x.curve

theorem Slot.active_iff (x : Slot H d) : x.active ↔ mass d x.start x.curve ≠ 0 := by simp [active]

theorem activeSize (s : Sorted (absKeys H d) xs ys)
    (all : ∀ x ∈ xs, Held U d x.start x.curve) :
    (ys.filter Slot.active).length ≤ U.length := by
  have strict : Strict (absKeys H d) (ys.filter Slot.active) :=
    List.Pairwise.filter _ s.sorted
  apply strict.count U Slot.label
  · intro x y e
    apply (slotKey ..).mp
    simp only [Slot.label,lab,Label.mk.injEq] at e
    rw [Slot.name,Slot.name,spanV,spanV,e.2.2,e.2.1]
  intro x mem
  obtain ⟨hy,pos⟩ := List.mem_filter.mp mem
  exact (all x (s.subset hy)).root (x.active_iff.mp pos)

def Slot.left (x : Slot H (d+1)) : Slot H d :=
  ⟨x.start,x.curve,x.up,x.bound,by have := x.top; have := width_next d; omega⟩

def Slot.right (x : Slot H (d+1)) : Slot H d :=
  ⟨x.start+width d,x.curve,x.up,x.bound,by have := x.top; rw [width_next] at this; omega⟩

def Slot.split (x : Slot H (d+1)) : List (Slot H d) :=
  if x.active then [x.left,x.right] else []

def below (xs : List (Slot H (d+1))) := xs.flatMap Slot.split

theorem belowSize (xs : List (Slot H (d+1))) :
    (below xs).length = (xs.filter Slot.active).length * 2 := by
  induction xs with
  | nil => simp [below]
  | cons x xs ih =>
    unfold below at *
    cases e : x.active <;> simp [Slot.split,e,ih,Nat.succ_mul]

theorem belowHeld {xs : List (Slot H (d+1))}
    (all : ∀ x ∈ xs, Held U (d+1) x.start x.curve) :
    ∀ x ∈ below xs, Held U d x.start x.curve := by
  intro x m
  obtain ⟨y,hy,k⟩ := List.mem_flatMap.mp m
  unfold Slot.split at k
  split at k
  · simp at k
    rcases k with rfl|rfl
    · exact (all _ hy).left
    exact (all _ hy).right
  contradiction

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def splitAbs : Code :=
  let t := arg.R.R
  let s := arg.R.L.R
  let m := arg.R.L.L.quot (lit 2)
  let L := (m.fork s).fork t.R.L
  let R := (m.fork (s.plus m)).fork t.R.R
  .test t.L (L.fork (R.fork (lit 0))) (lit 0)

def slotsBelow : Code := ((lit 0).fork arg).seq (gather splitAbs)
def slotsOrder : Code :=
  let w := arg.L.R
  let cmp := (lit 0).fork (arg.L.L.fork (w.fork w))
  (cmp.fork arg.R).seq (sortCode absCmp)

def nextSlots : Code :=
  let level := (arg.R.L.L.minus (lit 1)).fork (arg.R.L.R.quot (lit 2))
  level.fork (arg.L.seq slotsBelow)

def scanSlotsBody : Code :=
  let next := nextSlots.seq .again
  .test arg.L.L (slotsOrder.keep ((arg.L.fork next).seq joinCode)) (lit 0)

def scanSlots := Code.fn scanSlotsBody
def slotArgs (d : Nat) (xs : V) := V.pair (.pair (.num d) (.num (width d))) xs

def slotUnit (H t n : Nat) := sortSteps (orderTime H) n t + gatherCost n 0 2 + (n+1) + 1
def slotSteps (H t n d : Nat) := (d+1)*slotUnit H t n

def Seen (vs : List V) (f : Curve) : Nat → Nat → Prop
  | 0,_ => True
  | d+1,s => mass (d+1) s f ≠ 0 →
    spanV (d+1) s f ∈ vs ∧ Seen vs f d s ∧ Seen vs f d (s+width d)

variable {H d s n t : Nat} {f g : Curve} {b : Budget} {p : Code} {v : V}
  {vs zs : List V} {U : Pool}

theorem splitAbsRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (x : Slot H (d+1)) (p : Code) :
    Wire b p splitAbs (.pair (.num 0) x.name) (line Slot.name x.split) := by
  have e := Work.same b p (.pair (.num 0) x.name)
  have m := (e.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
  have hi := x.top
  rw [width_next] at hi
  have r := e.R.L.R.plus m (by omega)
  by_cases ne : mass (d+1) x.start x.curve ≠ 0
  · rw [Slot.split,ite_eq_left (x.active_iff.mpr ne)]
    exact e.R.R.L.nz ne (((m.fork e.R.L.R).fork e.R.R.R.L).fork
      (((m.fork r).fork e.R.R.R.R).fork Work.zero))
  rw [Slot.split,ite_eq_right (mt x.active_iff.mp ne)]
  exact (e.R.R.L.out (congrArg V.num (show mass (d+1) x.start x.curve = 0 by omega))).iszero Work.zero

theorem slotsBelowRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (xs : List (Slot H (d+1))) (p : Code) :
    Work b p slotsBelow (line Slot.name xs) (line Slot.name (below xs)) (gatherCost xs.length 0 2) := by
  apply (Work.zero.fork (Work.same ..)).use
  exact gatherRun (fun x _ => by unfold Slot.split; split <;> simp)
    (fun x _ => splitAbsRun hp cap x _) _

theorem Seen.more (h : Seen vs f d s) (sub : vs ⊆ zs) : Seen zs f d s := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    intro pos
    obtain ⟨m,l,r⟩ := h pos
    exact ⟨sub m,ih l,ih r⟩

theorem Seen.same (h : Seen vs f d s) (eq : tab d s f = tab d s g) : Seen vs g d s := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    intro pos
    have massEq := congrArg V.left eq
    simp only [tab_mass,V.num.injEq] at massEq
    obtain ⟨m,l,r⟩ := h (by omega)
    rw [spanV,←eq]
    exact ⟨m,ih l (congrArg (fun t => t.right.left) eq),ih r (congrArg (fun t => t.right.right) eq)⟩

theorem Seen.copy {x y : Slot H d} (h : Seen vs y.curve d y.start) (e : x.name = y.name) :
    Seen vs x.curve d x.start := by
  simp only [Slot.name,spanV,V.pair.injEq,V.num.injEq] at e
  obtain ⟨⟨_,s⟩,t⟩ := e
  rw [s]
  rw [s] at t
  exact h.same t.symm

def Legit (U : Pool) (H : Nat) (v : V) :=
  ∃ d s f, v = spanV d s f ∧ d ≤ H ∧ Up f ∧ f (width H) ≤ width H ∧
    s+width d ≤ width H ∧ Held U d s f

structure SeenSet (U : Pool) (H d n : Nat) (xs : List (Slot H d)) (vs : List V) : Prop where
  size : vs.length ≤ d*n
  legal : ∀ v ∈ vs, Legit U H v
  covers : ∀ x ∈ xs, Seen vs x.curve d x.start

theorem SeenSet.push {xs ys : List (Slot H (d+1))}
    (sz : xs.length ≤ n) (dim : d+1 ≤ H) (all : ∀ x ∈ xs, Held U (d+1) x.start x.curve)
    (sorted : Sorted (absKeys H (d+1)) xs ys) (z : SeenSet U H d n (below ys) zs) :
    SeenSet U H (d+1) n xs (ys.map Slot.name ++ zs) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.length_append,List.length_map,Nat.succ_mul]
    have := sorted.size
    have := z.size
    omega
  · intro v m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
      exact ⟨d+1,x.start,x.curve,rfl,dim,x.up,x.bound,x.top,all x (sorted.subset hx)⟩
    exact z.legal _ r
  intro x m
  obtain ⟨y,hy,eq⟩ := sorted.covers x m
  apply Seen.copy (y := y) _ ((slotKey x y).mpr eq)
  intro pos
  have sub : ∀ a ∈ y.split, Seen (ys.map Slot.name ++ zs) a.curve d a.start :=
    fun a ha => (z.covers a (List.mem_flatMap.mpr ⟨y,hy,ha⟩)).more (List.subset_append_right ..)
  rw [Slot.split,ite_eq_left (y.active_iff.mpr pos)] at sub
  exact ⟨List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hy,rfl⟩)),
    sub _ (List.mem_cons_self ..),sub _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {H d s u n m t : Nat} {b : Budget} {p : Code} {U : Pool}
  {xs : List (Slot H d)} {fs : List Curve}

theorem mapLine {α : Type} (e : α → V) (xs : List α) :
    line id (xs.map e) = line e xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,line,line,ih]; rfl

theorem slotPrices (le : d+1 ≤ H) (sz : n ≤ m) (sub : s ≤ n) :
    sortSteps (orderTime (d+1)) n t +
      (0 + (0+gatherCost s 0 2 + slotSteps H t m d) + (s+1)) + 1 ≤
        slotSteps H t m (d+1) := by
  have g := Nat.mul_le_mul_right (0+2+2) (Nat.le_trans sub sz)
  have e := sortMono (t := t) le sz
  rw [slotSteps,slotSteps,Nat.succ_mul (d+1)]
  unfold slotUnit gatherCost
  omega

theorem slotRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (le : d ≤ H) (sz : xs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n)
    (ready : ∀ x ∈ xs, Held U d x.start x.curve) (p : Code) :
    ∃ vs, SeenSet U H d n xs vs ∧ Work b p scanSlots (slotArgs d (line Slot.name xs))
      (line id vs) (slotSteps H t n d) := by
  induction d with
  | zero =>
    have a := Work.same b scanSlotsBody (slotArgs 0 (line Slot.name xs))
    exact ⟨[],⟨by simp,by simp,fun _ _ => True.intro⟩,(Work.enter (a.L.L.iszero Work.zero)).weaken
      (by simp [slotSteps,slotUnit])⟩
  | succ d ih =>
    obtain ⟨ys,ord,order⟩ := sortRun (absCompare hp cap (d+1)) (Nat.le_trans sz lim) scanSlotsBody
    have ny : (below ys).length ≤ n := by
      rw [belowSize]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (activeSize ord ready)) fits
    obtain ⟨zs,seen,run⟩ := ih (by omega) ny (belowHeld (fun y hy => ready _ (ord.subset hy)))
    have e := Work.same b scanSlotsBody (slotArgs (d+1) (line Slot.name xs))
    have args := Work.zero.fork (e.L.L.fork (e.L.R.fork e.L.R))
    have q := (args.fork e.R).use order
    have v := Work.same b scanSlotsBody (V.pair (line Slot.name ys) (slotArgs (d+1) (line Slot.name xs)))
    have m := (v.R.L.R.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have dim := v.R.L.L.minus (Work.lit (by omega : 1 ≤ b.cap))
    have nx := (dim.fork m).fork (v.L.use (slotsBelowRun hp cap ys _))
    have prep := v.L.fork (nx.seq run.again)
    have join := joinRun (b := b) id (ys.map Slot.name) zs scanSlotsBody
    rw [mapLine,List.length_map] at join
    have result := q.keep (prep.seq join)
    exact ⟨_,seen.push sz le ready ord,(Work.enter (e.L.L.nz (Nat.succ_ne_zero _) result)).weaken
      (slotPrices le sz ord.size)⟩

theorem renameList {α β : Type} {P : β → Prop} {e : α → V} {z : β → V} {xs : List α}
    (cv : ∀ x ∈ xs, ∃ y, P y ∧ z y = e x) :
    ∃ ys, ys.length = xs.length ∧ line z ys = line e xs ∧
      (∀ y ∈ ys, P y) ∧ ∀ x ∈ xs, ∃ y ∈ ys, z y = e x := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,h,e⟩ := cv x (List.mem_cons_self ..)
    obtain ⟨ys,sz,t,a,w⟩ := ih (fun x m => cv x (List.mem_cons_of_mem _ m))
    refine ⟨y::ys,by simp [sz],by rw [line,line,t,e],?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · exact h
      exact a _ m
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · exact ⟨y,List.mem_cons_self ..,e⟩
      obtain ⟨v,mem,eq⟩ := w _ m
      exact ⟨v,List.mem_cons_of_mem _ mem,eq⟩

def putSlot := ((arg.L.fork (lit 0)).fork arg.R).fork (lit 0)
def liftSlots := gather putSlot

theorem liftSlotsRun (H : Nat) (fs : List Curve) (b : Budget) (p : Code) :
    Work b p liftSlots (.pair (.num (width H)) (line (surface H) fs)) (line (spanV H 0) fs)
      (gatherCost fs.length 0 1) := by
  have u : fs.flatMap (fun f => [f]) = fs := by simp
  have w := gatherRun (b := b) (q := putSlot) (v := .num (width H)) (e := surface H)
    (g := fun f => [f]) (z := spanV H 0) (xs := fs) (j := 0)
    (k := 1) (fun _ _ => Nat.le_refl _) (fun f _ => by
      have r := Work.same b (gatherBody putSlot) (.pair (.num (width H)) (surface H f))
      exact ((r.L.fork Work.zero).fork r.R).fork Work.zero) p
  rwa [u] at w

def findSlots : Code :=
  (arg.L.fork ((arg.L.R.fork arg.R).seq liftSlots)).seq scanSlots

def findCost (H t n : Nat) := gatherCost n 0 1 + slotSteps H t n H

structure SeenList (U : Pool) (H n : Nat) (fs : List Curve) (vs : List V) : Prop where
  size : vs.length ≤ H*n
  legal : ∀ v ∈ vs, Legit U H v
  covers : ∀ f, Holds H fs f → Seen vs f H 0

theorem findRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held U H 0 f)
    (sz : fs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n) (p : Code) :
    ∃ vs, SeenList U H n fs vs ∧ Work b p findSlots (slotArgs H (line (surface H) fs))
      (line id vs) (findCost H t n) := by
  obtain ⟨xs,size,rename,h,w⟩ := renameList (xs := fs) (e := spanV H 0) (z := Slot.name)
    (P := fun x : Slot H H => Held U H x.start x.curve)
    (fun f m => ⟨⟨0,f,(ok _ m).1,(ok _ m).2,by omega⟩,held _ m,rfl⟩)
  have e := Work.same b p (slotArgs H (line (surface H) fs))
  have start := e.L.fork ((e.L.R.fork e.R).use ((liftSlotsRun H fs b p).out rename.symm))
  obtain ⟨vs,s,run⟩ := slotRun hp cap (Nat.le_refl _) (show xs.length ≤ n by omega) lim fits h p
  refine ⟨_,⟨s.size,s.legal,?_⟩,(start.seq run).weaken ?_⟩
  · intro f hf
    obtain ⟨g,m,e⟩ := hf
    obtain ⟨x,hx,eq⟩ := w _ m
    simp only [Slot.name,spanV,V.pair.injEq,V.num.injEq] at eq
    have ready := s.covers x hx
    obtain ⟨⟨_,z⟩,t⟩ := eq
    rw [z] at ready t
    exact ready.same (t.trans e)
  · have v := Nat.mul_le_mul_right (0+1+2) sz
    unfold findCost gatherCost
    omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Visit the compiled record for one absolute position and word.
The compilation has already been charged against all positive labels.
Only one group of guide levels is visited for harvesting. -/

def ticket (H u k : Nat) (S : Strip) (v : V) :=
  V.pair (.pair (.num (width H)) (.num (width u))) (.pair (.num k) (stripV H S v))

def assembleRecord := (arg.R.fork arg.L.R).seq compileCode
def readRecord : Code :=
  let stamps := (arg.L.L.R.fork arg.R.L.L).seq harvest
  .test arg.L.L.tag stamps.R (lit 0)

def processRecord := assembleRecord.keep readRecord

def WarmRecord (b : Budget) (H u : Nat) (gs : List Curve) (R : V) :=
  ∀ l T, R.left = .pair (.num l) T → Stocked b H u gs T

def PreparedSlot (b : Budget) (H u k : Nat) (S : Strip) (v : V) (gs : List Curve) (x : V) :=
  ∃ R p, Wire b p compileCode (.pair x (.pair (.num k) (stripV H S v))) R ∧
    WarmRecord b H u gs R

def reelCost (H u k : Nat) := harvestSteps H u k k

variable {b c a : Budget} {H u k n d s : Nat} {fs gs : List Curve} {R v x : V}
  {U : Pool} {S : Strip} {p : Code}

theorem PreparedSlot.more (t : PreparedSlot b H u k S v fs x) (sub : fs ⊆ gs) :
    PreparedSlot b H u k S v gs x := by
  obtain ⟨R,p,a,r⟩ := t
  exact ⟨R,p,a,fun i T e => (r i T e).more sub⟩

theorem processRun (base : Supplied a H S v) (mode : GroupSize H k) (pos : 0 < u)
    (eq : a.cap = b.cap) (paid : Provisioned a b H k S v U)
    (legal : Legit U H x) (p : Code) :
    let w := V.pair (ticket H u k S v) x
    ∃ gs : List Curve, gs.length ≤ width k ∧ (∀ g ∈ gs, FromStamp S.right H g) ∧
      Work b p processRecord w (line (surface H) gs) (reelCost H u k) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p processRecord w → PreparedSlot c H u k S v gs x := by
  obtain ⟨d,s,f,rfl,dim,hf,bound,top,hold⟩ := legal
  obtain ⟨R,comp,run⟩ := compile_work base mode eq paid hold hf bound dim top p _ (.enter _)
  have wire : Wire b p compileCode (compileArgs H k S v d s f) R := run
  let w := V.pair (ticket H u k S v) (spanV d s f)
  have e := Work.same b p w
  have prep := (e.R.fork e.L.R).use wire
  have reserve : ∀ c : Budget, c.cap = b.cap → Cached c p processRecord w →
      Wire c p compileCode (compileArgs H k S v d s f) R := by
    intro c eq' h
    exact ((h.before.fork.1.after ((Work.same c p w).R.fork (Work.same ..).L.R)).result
      wire eq')
  have hp := base.hp
  have cap := base.capacity
  cases comp with
  | direct loc =>
    have a := Work.same b p (.pair (trivialV s) w)
    exact ⟨[],Nat.zero_le _,by simp,(prep.keep (a.L.L.atom Work.zero)).weaken (Nat.zero_le _),
      fun c z h => ⟨_,p,reserve c z h,by intro i T t; contradiction⟩⟩
  | @pair d s T A B loc stitch left right =>
    obtain ⟨es,gs,_,sz,valid,job,ready⟩ := findStamps (b := b) pos (by omega) (by omega) stitch (stride_le ..)
    let R := V.pair (.pair (.num s) T) (.pair A B)
    have z := Work.same b p (.pair R w)
    have call := (z.L.L.R.fork z.R.L.L).use (job p)
    have fee := Nat.mul_le_mul_right (harvestUnit H u k) (branches_mono (stride_le k (d+1)))
    refine ⟨gs,Nat.le_trans sz (width_mono (stride_le ..)),valid,
      (prep.keep (z.L.L.node call.R)).weaken (by unfold reelCost harvestSteps; omega),?_⟩
    intro c ec hot
    refine ⟨_,p,reserve c ec hot,?_⟩
    intro i Q t
    have eqT : T = Q := (V.pair.inj t).2
    subst Q
    have z' := Work.same c p (.pair R w)
    have v := recover hot (prep.fork (Work.same ..)) ec
    exact ready c ec p ((v.node z'.L.L).before.after (z'.L.L.R.fork z'.R.L.L))

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {b c a : Budget} {H u k n d s : Nat} {fs gs : List Curve} {R v x : V}
  {U : Pool} {S : Strip} {p : Code} {vs : List V} {f : Curve}

/-- Select logical names for the output of the deterministic list
program. This choice is confined to the proof. -/
theorem chooseOutputs {α β : Type} {xs : List α} {P : α → List β → Prop}
    (h : ∀ a ∈ xs, ∃ ys, P a ys) : ∃ g : α → List β, ∀ a ∈ xs, P a (g a) := by
  classical
  induction xs with
  | nil => exact ⟨fun _ => [],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,k⟩ := h x (List.mem_cons_self ..)
    obtain ⟨g,u⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨fun a => if a = x then ys else g a,?_⟩
    intro a ha
    by_cases eq : a = x
    · simpa [eq] using k
    · simpa [eq] using u a ((List.mem_cons.mp ha).resolve_left eq)

def fileRecords := gather processRecord
def fileTime (H u k n : Nat) := gatherCost n (reelCost H u k) (width k)

theorem fileRun (base : Supplied a H S v) (mode : GroupSize H k) (pos : 0 < u)
    (eq : a.cap = b.cap) (paid : Provisioned a b H k S v U)
    (legal : ∀ x ∈ vs, Legit U H x) (p : Code) :
    let w := V.pair (ticket H u k S v) (line id vs)
    ∃ gs, gs.length ≤ vs.length*width k ∧ (∀ g ∈ gs, FromStamp S.right H g) ∧
      Work b p fileRecords w (line (surface H) gs) (fileTime H u k vs.length) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p fileRecords w →
        ∀ x ∈ vs, PreparedSlot c H u k S v gs x := by
  obtain ⟨g,h⟩ := chooseOutputs (xs := vs) (fun x m => processRun base mode pos eq paid
    (legal x m) (gatherBody processRecord))
  have fits := fun x m => (h x m).1
  have run := gatherRun (e := id) (z := surface H) fits (fun x m => (h x m).2.2.1) p
  refine ⟨vs.flatMap g,flatBound fits,?_,run,?_⟩
  · intro f mem
    obtain ⟨x,m,t⟩ := List.mem_flatMap.mp mem
    exact (h x m).2.1 _ t
  intro c ec hot x m
  exact ((h x m).2.2.2 c ec (gatherCached hot m)).more
    (fun {y} t => List.mem_flatMap.mpr ⟨x,m,t⟩)

inductive Equipped (b : Budget) (H u : Nat) (gs : List Curve) : V → Prop
  | unit (s : Nat) : Equipped b H u gs (trivialV s)
  | pair {s T A B} : Stocked b H u gs T → Equipped b H u gs A → Equipped b H u gs B →
      Equipped b H u gs (.pair (.pair (.num s) T) (.pair A B))

def Usable (b : Budget) (H u k : Nat) (S : Strip) (v : V) (gs : List Curve) (f : Curve)
    (d s : Nat) :=
  ∃ R, Compiled S H k f d s R ∧ Equipped b H u gs R ∧
    ∀ p q, Calls p q compileBody → Wire b p (unlessSimple q) (compileArgs H k S v d s f) R

theorem rightCopy {y : V} {f q : Code} (h : Work b f (.fork q arg.L) x y n) :
    y.right = x.left := by
  obtain ⟨_,_,_,t⟩ := h
  cases t with
  | call c => cases c
  | fork _ u =>
    obtain ⟨_,z⟩ := Wire.trace (Work.same b f x).L
    exact (u.unique z).1

theorem usable (data : Supplied b H S v) (mode : GroupSize H k)
    (stored : ∀ x ∈ vs, PreparedSlot b H u k S v gs x) (seen : Seen vs f d s)
    (hf : Up f) (bound : f (width H) ≤ width H) (dim : d ≤ H) (top : s+width d ≤ width H) :
    Usable b H u k S v gs f d s := by
  induction d generalizing s with
  | zero =>
    exact ⟨_,.direct (S.single f (Nat.le_refl _)),.unit _,fun _ _ _ => compile_unit ..⟩
  | succ d ih =>
    by_cases z : mass (d+1) s f = 0
    · exact ⟨_,.direct (S.zero hf z (Nat.le_refl _)),.unit _,fun _ _ _ => compile_empty _ _ _ z⟩
    obtain ⟨mem,ls,rs⟩ := seen z
    have wh := width_next d
    obtain ⟨A,left,hotL,l⟩ := ih ls (by omega) (by omega)
    obtain ⟨B,right,hotR,r⟩ := ih rs (by omega) (by omega)
    have both := compile_children data.hp (by have := data.capacity; omega) top (l _ _ .repeat) (r _ _ .repeat)
    obtain ⟨T,valid,run⟩ := compile_merge data mode hf bound dim top left right
    have step := Work.enter (f := arg) (both.seq run)
    obtain ⟨Z,p,hz,h⟩ := stored _ mem
    have e := Work.same b p (compileArgs H k S v (d+1) s f)
    have ready := ((hz.cached.yes e.L.R.L z).node e.L.R.R).frame arg
    have paid := ready.result step rfl
    have same := hz.unique (use_compile paid.reframe z)
    subst Z
    refine ⟨T,valid,?_,?_⟩
    · have e : T.right = V.pair A B := rightCopy run
      cases valid with
      | direct => exact .unit _
      | pair _ _ _ _ =>
        obtain ⟨rfl,rfl⟩ := V.pair.inj e
        exact .pair (h _ _ rfl) hotL hotR
    intro p q calls
    apply use_compile _ z
    cases calls with
    | enter => exact paid.reframe
    | «repeat» => exact paid.again

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def makeGuides : Code :=
  let H := arg.L.R.R.L.L.L
  let xs := ((H.fork arg.L.L.L).fork arg.R).seq findSlots
  (arg.L.fork xs).seq fileRecords

def guideTime (H u k n t : Nat) :=
  n*(tableSteps H k+1) + (0 + findCost H t n + fileTime H u k (H*n))

def witnessCount (H k n : Nat) := H*n*width k

def Installed (b : Budget) (H u k : Nat) (S : Strip) (v : V) (fs gs : List Curve) :=
  Supplied b H S v → ∀ f, Holds H fs f → Up f → f (width H) ≤ width H →
    Usable b H u k S v gs f H 0

variable {b c : Budget} {H u k n t : Nat} {fs gs : List Curve} {v : V}
  {U : Pool} {S : Strip} {p : Code}

theorem guidesRun (data : Supplied b H S v) (mode : GroupSize H k) (pos : 0 < u)
    (ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held U H 0 f)
    (sz : fs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n) (p : Code) :
    let x := V.pair (ticket H u k S v) (line (surface H) fs)
    ∃ gs, gs.length ≤ witnessCount H k n ∧ (∀ g ∈ gs, FromStamp S.right H g) ∧
      Work b p makeGuides x (line (surface H) gs) (guideTime H u k n t) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p makeGuides x → Installed c H u k S v fs gs := by
  obtain ⟨K,len,paid⟩ := reserve_labels b H k S v U
  let a : Budget := ⟨b.cap,K++b.shared⟩
  have hp : 2 ≤ a.cap := data.hp
  have cap : width H ≤ a.cap := by change width H ≤ b.cap; have := data.capacity; omega
  obtain ⟨vs,s,run⟩ := findRun hp cap ok held sz lim fits p
  obtain ⟨gs,count,legal,job,ready⟩ := fileRun (b := a) data mode pos rfl paid s.legal p
  let x := V.pair (ticket H u k S v) (line (surface H) fs)
  have e := Work.same a p x
  have names := e.L.fork (((e.L.R.R.L.L.L.fork e.L.L.L).fork e.R).use run)
  have setup := Work.pay (b := b) K (names.seq job)
  refine ⟨gs,Nat.le_trans count (Nat.mul_le_mul_right _ s.size),legal,setup.weaken ?_,?_⟩
  · have e := Nat.mul_le_mul_right (tableSteps H k+1) (show U.length ≤ n by omega)
    have u := Nat.mul_le_mul_right (reelCost H u k+width k+2) s.size
    unfold guideTime fileTime gatherCost
    omega
  intro c eq hot sup f m hf bound
  have saved := ready c eq (recover hot names eq)
  exact usable sup mode saved (s.covers f m) hf bound (Nat.le_refl _) (by omega)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Count the normalized names introduced by stamps. Padding fills
one side of a single binary path with shared all-one words. -/

variable {H h s t a u d n k : Nat} {w : List Nat} {U : List V} {P : Pool}
  {f : Curve} {b : Budget} {v : V} {S : Strip} {gs rs : List Curve}

theorem keptJoin (l : Kept U h (tab h s f)) (r : Kept U h (tab h (s+width h) f)) :
    Kept (tab (h+1) s f :: U) (h+1) (tab (h+1) s f) := by
  have sub : U ⊆ tab (h+1) s f :: U := List.subset_cons_of_subset _ (List.Subset.refl _)
  exact ⟨.tail _ (.tail _ (.head _)),l.more sub,r.more sub⟩

theorem paddedKept (src : Kept U h (tab h s (score w a))) (lo : s ≤ a) (hi : a ≤ s+width h) :
    ∃ L : List V, L.length ≤ h ∧ Kept (L++U) h (tab h s (padded w a)) := by
  induction h generalizing s with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    by_cases small : a ≤ s
    · rw [←extendFloor_after w small]
      exact src
    rw [←extendFloor_before w (by rw [width_zero]; omega : s+width 0 ≤ a)]
    exact Kept.ones ..
  | succ h ih =>
    have wh := width_next h
    rcases Nat.le_total a (s+width h) with lt|gt
    · obtain ⟨L,size,left⟩ := ih src.2.1 lo lt
      have right : Kept (L++U) h (tab h (s+width h) (padded w a)) := by
        rw [←extendFloor_after w lt]
        exact (Kept.more (h := h) src.2.2 (List.subset_append_right ..))
      exact ⟨_::L,Nat.succ_le_succ size,keptJoin left right⟩
    · obtain ⟨L,size,right⟩ := ih (s := s+width h) src.2.2 gt (by omega)
      have left : Kept (L++U) h (tab h s (padded w a)) := by
        rw [←extendFloor_before w gt]
        exact Kept.ones ..
      exact ⟨_::L,Nat.succ_le_succ size,keptJoin left right⟩

def stampNames (H : Nat) := H+searchCost H H

theorem stampKept (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : FromStamp S.right H f) :
    ∃ L : List V, L.length ≤ stampNames H ∧ Kept (L++P.map Label.value) H (surface H f) := by
  obtain ⟨x,y,_,hy,rfl⟩ := src
  have := data.capacity
  have := data.order
  obtain ⟨M,mc,q⟩ := (pool.profile (by omega) data.size data.values
    (Nat.le_max_left S.first (S.last-x)) (by omega) hy arg).2
  obtain ⟨L,len,e⟩ := paddedKept (heldKept q (score_up _ _)) (Nat.zero_le _) (by omega)
  rw [List.map_append] at e
  exact ⟨L++M.map Label.value,by rw [List.length_append,List.length_map,stampNames]; omega,
    by rw [List.append_assoc]; exact e⟩

def rightWords (gs rs : List Curve) := id :: (gs++rs)
def savedNames (H g r : Nat) := g*stampNames H+r

theorem allKept (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : ∀ g ∈ gs, FromStamp S.right H g) {Q : Pool}
    (valid : ∀ f ∈ rs, Up f) (held : ∀ f ∈ rs, Held (Q++P) H 0 f) :
    ∃ U : List V, U.length ≤ savedNames H gs.length (Q.length+P.length) ∧
      ∀ f ∈ rightWords gs rs, Kept U H (surface H f) := by
  obtain ⟨L,sz,all⟩ := collect (P := fun f W => Kept (W++P.map Label.value) H (surface H f))
    (fun _ _ _ h sub => h.more (List.append_subset.mpr ⟨sub.trans (List.subset_append_left ..),
      List.subset_append_right ..⟩)) (fun _ m => stampKept data pool (src _ m))
  refine ⟨L++(Q++P).map Label.value,by
    rw [List.length_append,List.length_map,List.length_append,savedNames]; omega,?_⟩
  intro f m
  rcases List.mem_cons.mp m with rfl|m
  · exact Kept.ones ..
  rcases List.mem_append.mp m with a|a
  · apply (all _ a).more
    rw [List.map_append]
    exact List.append_subset.mpr ⟨List.subset_append_left ..,
      List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)⟩
  exact (heldKept (held _ a) (valid _ a)).more (List.subset_append_right ..)

theorem correctRight (src : ∀ g ∈ gs, FromStamp S.right H g)
    (valid : ∀ f ∈ rs, Up f ∧ f (width H) ≤ width H) :
    ∀ f ∈ rightWords gs rs, Up f ∧ f (width H) ≤ width H := by
  intro f m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨fun _ _ le => le,Nat.le_refl _⟩
  rcases List.mem_append.mp m with a|a
  · obtain ⟨x,y,_,_,rfl⟩ := src _ a
    exact ⟨padded_up _ _,padded_le ..⟩
  exact valid _ a

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! The catalog includes all gathered right-hand words, all captured
stamps and the all-one word. Use 32 digits in radix 2^H. -/

def rankDigits := 32
def sortHeight (H : Nat) := H*rankDigits

def bookCfg (H u : Nat) :=
  V.pair (.pair (.num u) (.num (width u))) (.pair (.num H) (.num (width H)))

def readWords : Code :=
  let start := arg.L.R.L.seq (.fn unitBody)
  let join := arg.R.seq joinCode
  start.fork join

def writeArgs : Code :=
  let cfg := arg.R.L
  let n := cfg.R.R
  let pg := cfg.R.L.fork ((n.fork (lit rankDigits)).fork arg.L)
  cfg.L.fork (n.fork pg)

def rightCode := readWords.keep (writeArgs.seq books)

def rightTime (H u n m : Nat) :=
  (H+1+(m+1)) + bookSteps H u n rankDigits (sortHeight H) H

def Searchable (b : Budget) (H u : Nat) (gs rs : List Curve) (T : V) :=
  ∀ f g, Holds H gs f → (g = id ∨ Holds H rs g) → Up f → Up g →
    Across b u rankDigits H T f g

variable {b c : Budget} {H u n m : Nat} {gs rs : List Curve} {T : V} {p : Code} {U : List V}

theorem writeWire (dc : rankDigits ≤ b.cap) (H u : Nat) (w g : V) (p : Code) :
    Wire b p writeArgs (.pair w (.pair (bookCfg H u) g))
      (bookArgs u H (width H) rankDigits w) := by
  have e := Work.same b p (V.pair w (.pair (bookCfg H u) g))
  have f := e.R.L
  exact f.L.fork (f.R.R.fork (f.R.L.fork ((f.R.R.fork (Work.lit dc)).fork e.L)))

theorem catalogRight (ready : Roster b H u (width H) (width H) n rankDigits (sortHeight H) U)
    (valid : ∀ f ∈ rightWords gs rs, Up f ∧ f (width H) ≤ width H)
    (kept : ∀ f ∈ rightWords gs rs, Kept U H (surface H f))
    (sz : (rightWords gs rs).length ≤ n) (le : gs.length ≤ m) (p : Code) :
    let x := V.pair (bookCfg H u) (.pair (line (surface H) gs) (line (surface H) rs))
    ∃ T, Work b p rightCode x T (rightTime H u n m) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p rightCode x → Searchable c H u gs rs T := by
  obtain ⟨xs,len,names,data,reps⟩ := renameList (xs := rightWords gs rs) (e := surface H)
    (z := StripWord.name) (P := fun x : StripWord H (width H) => Kept U H x.name)
    (fun f h => ⟨⟨f,(valid f h).1,mass_le (valid f h).1 (by rw [Nat.zero_add]; exact (valid f h).2)⟩,
      kept _ h,rfl⟩)
  have size : xs.length ≤ n := by omega
  have ne : xs ≠ [] := by
    intro empty
    rw [empty,List.length_nil,rightWords,List.length_cons] at len
    omega
  obtain ⟨T,setup,post⟩ := buildBooks ready (Nat.le_refl _) size ne data p
  let X := V.pair (bookCfg H u) (.pair (line (surface H) gs) (line (surface H) rs))
  have e := Work.same b p X
  have first := e.L.R.L.use (unit_work (Nat.le_of_succ_le ready.cap) 0 p)
  have join := e.R.use (joinRun _ gs rs p)
  have w : Work b p readWords X (line StripWord.name xs) (H+1+(gs.length+1)) :=
    (first.fork join).out names.symm
  have args := writeWire ready.dc H u (line StripWord.name xs) X.right p
  refine ⟨_,(w.keep (args.use setup)).weaken (by unfold rightTime; omega),?_⟩
  intro c eq hot
  have ready' := post c eq (recover (recover hot (w.fork (Work.same ..)) eq) args eq)
  intro f g src q hf hg
  apply ready' _ _ hf hg
  · obtain ⟨y,m,e⟩ := src
    obtain ⟨x,hx,u⟩ := reps y (.tail _ (List.mem_append.mpr (.inl m)))
    exact ⟨x,hx,u.trans e⟩
  rcases q with rfl|⟨y,m,e⟩
  · exact reps _ (List.mem_cons_self ..)
  obtain ⟨x,hx,u⟩ := reps y (.tail _ (List.mem_append.mpr (.inr m)))
  exact ⟨x,hx,u.trans e⟩

end RangeLIS.Fast
