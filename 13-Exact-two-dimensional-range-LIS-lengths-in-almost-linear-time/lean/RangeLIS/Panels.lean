module

public import RangeLIS.Windows
public import RangeLIS.Witnesses

@[expose] public section

/-!
Sampling a later row at all atomic boundaries. A sample stores both
neighboring winners and the complete right profile at the crossing column.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {b c : Budget} {C : Game} {v : V} {X a e d t n j i : Nat} {p : Code}

structure Inspect (b : Budget) (C : Game) (v : V) (j : Nat) : Prop where
  two : 2 ≤ b.cap
  cap : C.N+1 ≤ b.cap
  poll : Probes b pollCode v C.P C.l C.r C.N j
  make : Produces b v C.P C.G C.l C.r C.H j

def rowContext (v : V) (N X : Nat) := V.pair (.pair v (.num N)) (.num X)
def sampleArgs (C : Game) (v : V) (X t : Nat) :=
  V.pair (rowContext v C.N X) (.num t)

def sample (C : Game) (X t : Nat) :=
  V.pair (beacon C.H (C.mark X t) (C.reference X t)) (.num (C.rightMark X t))

def inspectBody :=
  let span := arg.L.L.fork ((lit 0).fork arg.R)
  let query := (span.fork arg.L.R).fork ((lit 0).fork arg.L.L.R)
  let column := query.seq (bisectCode (acrossCheck pollCode))
  let ticket := arg.R.L.L.L.fork (arg.R.L.R.fork arg.L)
  let one := ticket.seq beaconCode
  let pos := Code.test (arg.L.L.less arg.R.R.R) (arg.R.L.minus (lit 1)) arg.R.L
  let other := (arg.R.R.L.L.L.fork (arg.R.R.L.R.fork pos)).seq pollCode
  column.keep (one.keep (arg.L.fork other))

def sampleCost (H j : Nat) := bisectCost (H+1) j + (j+j+(0+j)) + 1

theorem sampleRun (ok : Inspect b C v j) (hx : X < C.N) (t : Nat) (p : Code) :
    Work b p (.fn inspectBody) (sampleArgs C v X t) (sample C X t) (sampleCost C.H j) := by
  have cap : width C.H ≤ b.cap := Nat.le_trans (Nat.le_succ _) ok.cap
  obtain ⟨y,fst,search⟩ := across_work ok.two cap C.contest ok.poll hx 0 t inspectBody
  have col : C.col X t = y := C.colEq fst
  subst y
  let argV := sampleArgs C v X t
  have s := Work.same b inspectBody argV
  have epoch := s.L.L.fork (Work.zero.fork s.R)
  have column := ((epoch.fork s.L.R).fork (Work.zero.fork s.L.L.R)).use search
  have r := Work.same b inspectBody (V.pair (.num (C.col X t)) argV)
  have one := (r.R.L.L.L.fork (r.R.L.R.fork r.L)).use (ok.make _ _ hx fst.stop inspectBody)
  have u := Work.same b inspectBody (V.pair (beacon C.H (C.mark X t) (C.reference X t))
    (.pair (.num (C.col X t)) argV))
  have other : Wire b inspectBody
      (.test (arg.L.L.less arg.R.R.R) (arg.R.L.minus (lit 1)) arg.R.L)
      (.pair (beacon C.H (C.mark X t) (C.reference X t)) (.pair (.num (C.col X t)) argV))
      (.num (C.neighbor X t)) := by
    unfold Game.neighbor
    split
    next lt => exact u.L.L.lt u.R.R.R lt (u.R.L.minus (Work.lit (Nat.le_trans (by decide) ok.two)))
    next ge => exact u.L.L.ge u.R.R.R (Nat.le_of_not_lt ge) u.R.L
  have lim : C.neighbor X t ≤ C.N := by
    have h : C.col X t ≤ C.N := fst.stop
    unfold Game.neighbor; split <;> omega
  have next := (u.R.R.L.L.L.fork (u.R.R.L.R.fork other)).use (ok.poll _ _ hx lim inspectBody)
  exact Work.enter (column.keep (one.keep (u.L.fork next)))

structure Layout (C : Game) (e d : Nat) : Prop where
  start : aligned (width d) C.l
  stop : C.l+width d = C.r
  floor : e ≤ d

theorem Layout.whole (L : Layout C e d) : Window C e C.l d :=
  ⟨Nat.le_refl _,Nat.le_of_eq L.stop,L.start,L.floor⟩

theorem Layout.atoms (_L : Layout C e d) : choices d e ≤ width d := width_mono (Nat.sub_le _ _)

theorem Layout.sub (L : Layout C e d) (lo : C.l ≤ t) (hi : t ≤ C.r)
    (al : aligned (width e) t) : ∃ i, i ≤ choices d e ∧ t = C.l + i*width e := by
  obtain ⟨i,p⟩ := L.whole.edges.1.minus al
  have eq : t = C.l + i*width e := by omega
  have le : i*width e ≤ choices d e * width e := by
    rw [choices,width_join L.floor]; have := L.stop; omega
  exact ⟨i,Nat.le_of_mul_le_mul_right le (width_pos _),eq⟩

theorem Layout.atMost (L : Layout C e d) (t : i ≤ choices d e) :
    C.l + i*width e ≤ C.N := by
  have a := Nat.mul_le_mul_right (width e) t
  rw [choices,width_join L.floor] at a
  have := L.whole.top
  omega

def references (C : Game) (X e d : Nat) :=
  items (fun i => C.reference X (C.l+i*width e)) (choices d e+1)

theorem referencesLen (C : Game) (X e d : Nat) :
    (references C X e d).length = choices d e+1 := itemsLength ..

theorem referencesGood (hx : X < C.N) (g : Curve) (m : g ∈ references C X e d) :
    FromStamp C.G C.H g := by
  obtain ⟨i,_,rfl⟩ := itemsMem.mp m
  exact ⟨_,_,hx,(C.first ..).stop,rfl⟩

def rowArgs (C : Game) (v : V) (X e d : Nat) :=
  V.pair (rowContext v C.N X) (.pair (.num C.l) (.pair (.num (width e)) (.num (width d))))

def sampleEach :=
  let i := arg.L.R.L.plus (arg.R.times arg.L.R.R.L)
  ((arg.L.L.fork i).seq (.fn inspectBody)).L.R

def sampleAll :=
  let n := (arg.R.R.R.quot arg.R.R.L).plus (lit 1)
  (arg.fork n).seq (enumCode sampleEach)

def samplesCost (H j e d : Nat) := enumCost (choices d e+1) (sampleCost H j)

theorem toSamples (hp : 1 ≤ b.cap) (cap : C.N+1 ≤ b.cap) (L : Layout C e d)
    (X : Nat) (v : V) (p : Code) :
    Wire b p (arg.fork ((arg.R.R.R.quot arg.R.R.L).plus (lit 1))) (rowArgs C v X e d)
      (.pair (rowArgs C v X e d) (.num (choices d e+1))) := by
  have s := Work.same b p (rowArgs C v X e d)
  have count := (s.R.R.R.quot s.R.R.L).out (congrArg V.num (width_div L.floor))
  have le := Nat.le_trans L.atoms (width_mono L.whole.height)
  exact s.fork (count.plus (Work.lit hp) (Nat.le_trans (Nat.succ_le_succ le) cap))

theorem toSample (cap : C.N+1 ≤ b.cap) (L : Layout C e d) (hi : i ≤ choices d e)
    (X : Nat) (v : V) (p : Code) :
    Wire b p (arg.L.L.fork (arg.L.R.L.plus (arg.R.times arg.L.R.R.L)))
      (.pair (rowArgs C v X e d) (.num i)) (sampleArgs C v X (C.l+i*width e)) := by
  have u := L.atMost hi
  have a := Work.same b p (V.pair (rowArgs C v X e d) (.num i))
  exact a.L.L.fork (a.L.R.L.plus (a.R.times a.L.R.R.L (show i*width e ≤ b.cap by omega))
    (show C.l+i*width e ≤ b.cap by omega))

def Sampled (b : Budget) (C : Game) (v : V) (e X : Nat) (gs : List Curve) :=
  ∀ t, C.l ≤ t → t ≤ C.r → aligned (width e) t →
    C.reference X t ∈ gs ∧ ∀ p, Wire b p (.fn inspectBody) (sampleArgs C v X t) (sample C X t)

theorem sampleAllRun (ok : Inspect b C v j) (L : Layout C e d) (hx : X < C.N) (p : Code) :
    Work b p sampleAll (rowArgs C v X e d) (line (surface C.H) (references C X e d))
      (samplesCost C.H j e d) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c p sampleAll (rowArgs C v X e d) →
      Sampled c C v e X (references C X e d) := by
  have one := Nat.le_trans (by decide : 1 ≤ 2) ok.two
  constructor
  · apply (toSamples one ok.cap L X v p).use
    apply enumRun (g := fun i => C.reference X (C.l+i*width e)) one
    intro i hi
    exact ((toSample ok.cap L (by omega : i ≤ choices d e) X v _).use
      (sampleRun ok hx _ _)).L.R
  intro c eq hot t lo hi al
  obtain ⟨i,s,rfl⟩ := L.sub lo hi al
  refine ⟨itemsMem.mpr ⟨i,by omega,rfl⟩,?_⟩
  have sc : 1 ≤ c.cap := by rw [eq]; exact one
  have sz : C.N+1 ≤ c.cap := by rw [eq]; exact ok.cap
  have prep := hot.after (toSamples sc sz L X v p)
  have h := enumCached sc prep (show i < choices d e+1 by omega)
  have call := h.before.before.after (toSample sz L s X v _)
  exact fun _ => (call.result (sampleRun ok hx _ _) eq).reframe

end RangeLIS.Blocks

/-!
Forming the two lists of feature keys. Query panels need only a cropped tree.
Guide panels use the prepared crossings on the later row.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {b : Budget} {h w i D H a e X j : Nat} {p q r s : Code} {u v : V} {C : Game}

def scaleInfo (h w : Nat) (src : V) :=
  V.pair (.pair (.num (width h)) (.num (width w))) src

def panelArg (D h w : Nat) (src : V) := V.pair (scaleInfo h w src) (.num (width D))

def panelG (C : Game) (v : V) (D a h w X : Nat) :=
  panelArg D h w (.pair (rowContext v C.N X) (.num a))

def panelR (D h w : Nat) (g : Curve) := panelArg D h w (tab h 0 g)

def skipCode (x y i : Code) :=
  let endIndex := (x.quot y).minus (lit 1)
  (i.minimum endIndex).times y

def stepSkip := skipCode arg.L.L.L arg.L.L.R arg.R

def tokenHead := arg.L.L.L.fork (arg.L.L.L.minus stepSkip)

def fromQuery := tokenHead.fork (arg.L.R.fork (lit 0))

def fromGuide :=
  let a := arg.L.R.R
  let cell := arg.L.R.L
  let N := cell.L.R
  let c := arg.L.L.L
  let sample := (cell.fork (a.plus stepSkip)).seq (.fn inspectBody)
  let span := (N.fork c).fork (N.minus (a.plus c))
  let word := (sample.L.R.fork span).seq pull
  tokenHead.fork (word.fork (lit 1))

def rightPanel := enumCode fromQuery
def leftPanel := enumCode fromGuide

theorem skipRun (f : Wire b p q v (.num (width h))) (g : Wire b p r v (.num (width w)))
    (pos : Wire b p s v (.num i)) (cap : width h ≤ b.cap) (one : 1 ≤ b.cap)
    (le : w ≤ h) : Wire b p (skipCode q r s) v (.num (skip h w i)) := by
  have k := (f.quot g).out (congrArg V.num (width_div le))
  have z := skip_bound le i
  exact (pos.minimum (k.minus (Work.lit one))).times g (show skip h w i ≤ b.cap by omega)

theorem tokenHeadRun (cap : width h ≤ b.cap) (one : 1 ≤ b.cap)
    (le : w ≤ h) (i : Nat) (v : V) (p : Code) :
    Wire b p tokenHead (.pair (scaleInfo h w v) (.num i))
      (.pair (.num (width h)) (.num (width h - skip h w i))) := by
  have e := Work.same b p (V.pair (scaleInfo h w v) (.num i))
  exact e.L.L.L.fork (e.L.L.L.minus (skipRun e.L.L.L e.L.L.R e.R cap one le))

theorem queryPanelRun (dim : h ≤ H) (g : Curve) (hg : Up g) (cap : width H ≤ b.cap)
    (one : 1 ≤ b.cap) (le : w ≤ h) (D : Nat) (p : Code) :
    Work b p rightPanel (panelR D h w g)
      (panelName (width D) (queryPanel dim w g hg)) (enumCost (width D) 0) := by
  apply enumRun (g := queryPanel dim w g hg) one
  intro i _
  have a := Work.same b (enumBody fromQuery) (V.pair (scaleInfo h w (tab h 0 g)) (.num i))
  exact (tokenHeadRun (Nat.le_trans (width_mono dim) cap) one le i _ _).fork (a.L.R.fork Work.zero)

theorem samplePart (hp : 2 ≤ b.cap) (s : Window C e a h) (f : Curve) (p : Code) :
    Work b p pull
      (.pair (tab C.H 0 f) (.pair (.pair (.num C.N) (.num (width h))) (.num (C.N-(a+width h)))))
      (tab h 0 (shifted f (C.N-(a+width h)))) (C.H+1) := by
  have hh := s.height
  have recov : C.H-(C.H-h) = h := by omega
  have al : aligned (step C.H (C.H-h)) (C.N-(a+width h)) := by
    unfold step; rw [recov]; exact s.back
  have top : C.N-(a+width h)+step C.H (C.H-h) ≤ width C.H := by
    unfold step; rw [recov]; have := s.top; change _ ≤ C.N; omega
  have run := pullRun hp al top f p
  unfold partArgs scale step at run
  rw [recov] at run
  exact run.weaken (by omega)

def guideUnit (H j : Nat) := 0 + (sampleCost H j + 0 + (H+1) + 0)

theorem guidePanelRun (ok : Inspect b C v j) (row : X < C.N) (s : Window C e a h)
    (le : w ≤ h) (D : Nat) (p : Code) :
    Work b p leftPanel (panelG C v D a h w X)
      (panelName (width D) (guidePanel C s.height a w X))
      (enumCost (width D) (guideUnit C.H j)) := by
  have one : 1 ≤ b.cap := Nat.le_trans (by decide) ok.two
  have big : C.N ≤ b.cap := Nat.le_trans (Nat.le_succ _) ok.cap
  have cap : width h ≤ b.cap := Nat.le_trans (width_mono s.height) big
  apply enumRun (g := guidePanel C s.height a w X) one
  intro i _
  let src := V.pair (rowContext v C.N X) (.num a)
  let P := enumBody fromGuide
  have out := Work.same b P (V.pair (scaleInfo h w src) (.num i))
  have a0 := out.L.R.R
  have cell := out.L.R.L
  have n := cell.L.R
  have k := skip_bound le i
  have top := s.top
  have c := out.L.L.L
  have off := skipRun c out.L.L.R out.R cap one le
  have t := a0.plus off (show a+skip h w i ≤ b.cap by omega)
  have z := (cell.fork t).use (sampleRun ok row (boundary a h w i) P)
  have span := (n.fork c).fork (n.minus (a0.plus c (Nat.le_trans top big)))
  have word := (z.L.R.fork span).seq (samplePart ok.two s (C.reference X (boundary a h w i)) P)
  exact (tokenHeadRun cap one le i src P).fork (word.fork (Work.lit one))

end RangeLIS.Blocks

/-!
Two exact directions use the earlier rank tables on the full profiles.
The prepared samples are addressed by absolute boundaries.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {C : Game} {b : Budget} {H x y X e a h w m D d u t j z k : Nat}
  {v B R : V} {gs rs : List Curve} {f : Code}

/-- The context remains fixed throughout a single group descent. -/
def station (C : Game) (D u X x y : Nat) (v R B : V) :=
  V.pair (.pair (.pair (.num C.N) (.num (width u))) (.pair (.num (width D)) (surface C.H (C.G x y))))
    (.pair (rowContext v C.N X) (.pair R B))

def atSample (C : Game) (X t i : Nat) :=
  V.pair (.num (C.mark X t)) (.pair (.num (C.rightMark X t)) (.num i))

def exactTest :=
  let left := arg.L.L.R
  let right := arg.R.L.L.R.R
  let n := arg.R.L.L.L.L
  let first := (n.minus (lit 1)).minus arg.L.L.L
  let limits := (first.fork n).fork arg.R.L.R.R.R
  let duel := ((left.fork right).fork limits).seq allCompare
  arg.L.L.L.fork (arg.L.R.fork duel.L)

def oneDirection :=
  let inspect := (arg.L.R.L.fork arg.R).seq (.fn inspectBody)
  inspect.keep exactTest

def exactTime (H u : Nat) := (rankDigits+2)*(6*levelCount H u+1)

def SeenSamples (b : Budget) (C : Game) (v : V) (e X : Nat) (gs : List Curve) :=
  ∀ t, C.l ≤ t → t ≤ C.r → aligned (width e) t →
    Holds C.H gs (C.reference X t) ∧ ∀ p, Wire b p (.fn inspectBody) (sampleArgs C v X t) (sample C X t)

theorem SeenSamples.grow {gs' : List Curve} (h : SeenSamples b C v e X gs)
    (ext : ∀ g, Holds C.H gs g → Holds C.H gs' g) : SeenSamples b C v e X gs' := by
  intro t lo hi al
  obtain ⟨k,m⟩ := h _ lo hi al
  exact ⟨ext _ k,m⟩

structure Directions (b : Budget) (C : Game) (e X x y u : Nat)
    (v B : V) (gs rs : List Curve) : Prop where
  pos : 0 < u
  one : 1 ≤ b.cap
  cap : C.N ≤ b.cap
  row : x ≤ X
  right : Holds C.H rs (C.G x y)
  samples : SeenSamples b C v e X gs
  book : Searchable b C.H u gs rs B

theorem Directions.atBoundary (data : Directions b C e X x y u v B gs rs)
    (lo : C.l ≤ t) (hi : t ≤ C.r) (al : aligned (width e) t)
    (D : Nat) (R : V) (p : Code) :
    ∃ i, Aims i (C.mark X t) (C.w x y) ∧
      Work b p oneDirection (.pair (station C D u X x y v R B) (.num t))
        (atSample C X t i) (exactTime C.H u) := by
  obtain ⟨held,saved⟩ := data.samples _ lo hi al
  let U := V.pair (station C D u X x y v R B) (.num t)
  let k := C.N-1-C.mark X t
  have direct := data.book _ _ held (.inr data.right) (padded_up _ _) (padded_up _ _)
  obtain ⟨z,c,w⟩ := direct.compare data.pos data.one data.cap (show k ≤ C.N by unfold k; omega)
    (Nat.le_refl _) p
  have aim := c.aim (rightValley C.strip data.row (C.col X t) y) (Nat.zero_le _) C.top
    (C.win X (C.col X t)) (C.win x y)
  have s := Work.same b p U
  have get := (s.L.R.L.fork s.R).use (saved p)
  have a := Work.same b p (V.pair (sample C X t) U)
  have n := a.R.L.L.L.L
  have first := (n.minus (Work.lit data.one)).minus a.L.L.L
  have limits := (first.fork n).fork a.R.L.R.R.R
  have run := ((a.L.L.R.fork a.R.L.L.R.R).fork limits).use w
  have flag : z.left = V.num z.left.read := by cases c <;> rfl
  refine ⟨_,aim,Work.weaken (get.keep (a.L.L.L.fork (a.L.R.fork (run.L.out flag)))) ?_⟩
  simp only [Nat.zero_add]
  exact Nat.mul_le_mul_left _ (travel_hi ..)

def twoDirections :=
  let t := arg.L.L
  let n := arg.L.R
  let go := fun pos => (arg.R.fork pos).seq oneDirection
  let a := arg.L.L
  let b := arg.L.R
  let pair := (a.L.fork a.R.R).fork (b.L.fork b.R)
  ((go t).fork (go (t.plus n))).keep (arg.R.L.fork pair)

def towardArgs (v : V) (t w : Nat) := V.pair (.pair (.num t) (.num (width w))) v

theorem Directions.pair (data : Directions b C e X x y u v B gs rs)
    (s : Window C e t w) (D : Nat) (R : V) (p : Code) :
    ∃ i j, Aims i (C.mark X t) (C.w x y) ∧ Aims j (C.mark X (t+width w)) (C.w x y) ∧
      Work b p twoDirections (towardArgs (station C D u X x y v R B) t w) (frame C X t w i j)
        (exactTime C.H u + exactTime C.H u) := by
  let V0 := towardArgs (station C D u X x y v R B) t w
  have l := s.base
  have r := s.stop
  obtain ⟨i,ck,fst⟩ := data.atBoundary l (by omega) s.edges.1 D R p
  obtain ⟨j,n,snd⟩ := data.atBoundary (by omega) r s.edges.2 D R p
  have a := Work.same b p V0
  have low := (a.R.fork a.L.L).use fst
  have high := (a.R.fork (a.L.L.plus a.L.R (Nat.le_trans s.top data.cap))).use snd
  have k := Work.same b p (V.pair (.pair (atSample C X t i) (atSample C X (t+width w) j)) V0)
  have pair := (k.L.L.L.fork k.L.L.R.R).fork (k.L.R.L.fork k.L.R.R)
  have result := (low.fork high).keep (k.R.L.fork pair)
  refine ⟨i,j,ck,n,?_⟩
  simpa only [twoDirections,V0,towardArgs,atSample,V.left,V.right,frame,Nat.add_zero] using result

end RangeLIS.Blocks

/-!
Keep aligned absolute positions in the outer key of each panel.
The two sides of a search use exactly the same position and resolutions.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {b : Budget} {p q : Code} {v : V} {k i j a h w H D m d : Nat}

/-- A common tag before the original lexicographic key. -/
def prependKey (f : α → Nat) (K : Keys α) : Keys α where
  key x := f x :: K.key x
  name x := .pair (.num (f x)) (K.name x)

def prependCode (q : Code) :=
  let a := arg.R.L.L
  let d := arg.R.R.L
  let tail := (arg.L.fork (arg.R.L.R.fork arg.R.R.R)).seq q
  Code.test (a.equal d) tail (a.less d)

theorem prependRun {K : Keys α} (ok : CanCompare b q v K k) (f : α → Nat) :
    CanCompare b (prependCode q) v (prependKey f K) k := by
  intro x y p
  let M := prependKey f K
  have e := Work.same b p (V.pair v (.pair (M.name x) (M.name y)))
  have u := e.R.L.L
  have z := e.R.R.L
  change ∃ i, (i ≠ 0 ↔ f x :: K.key x < f y :: K.key y) ∧ _
  rw [consLT]
  by_cases h : f x = f y
  · obtain ⟨i,g,t⟩ := ok x y p
    exact ⟨_,by simpa only [h,Nat.lt_irrefl,false_or,true_and,eq_self] using g,
      u.equal z (congrArg V.num h) ((e.L.fork (e.R.L.R.fork e.R.R.R)).use t)⟩
  obtain ⟨n,l,t⟩ := u.testLT z
  exact ⟨_,by simpa only [h,false_and,or_false] using l,
    u.different z (fun g => h (V.num.inj g)) (t.weaken (Nat.zero_le _))⟩

structure Sheet (H : Nat) where
  base : Nat
  height : Nat
  step : Nat
  tape : Panel H
  dim : height ≤ H
  le : step ≤ height

def Sheet.zone (x : Sheet H) := [x.base,width x.height,width x.step]

def Sheet.name (n : Nat) (x : Sheet H) : V :=
  .pair (.num x.base) (.pair (.num (width x.height)) (.pair (.num (width x.step)) (panelName n x.tape)))

abbrev Entry (H : Nat) := Bool × Sheet H

def badge (q : Bool) : V := if q then .pair (.num 0) (.num 0) else .num 0

def guideName (n : Nat) (x : Sheet H) := V.pair (badge false) (x.name n)
def userName (n : Nat) (x : Sheet H) := V.pair (badge true) (x.name n)

def pages (H D m d : Nat) : Features (Entry H) where
  key i x := x.2.zone ++ (x.2.tape i).key
  name x := .pair (badge x.1) (x.2.name (width D))
  ctx := .num (width D)
  levels := D
  scale := m
  depth := d

def pageCmp :=
  let rest := arg.L.fork (arg.R.L.R.fork arg.R.R.R)
  rest.seq (prependCode (prependCode (prependCode panelCmp)))

theorem pageFeasible (cap : width D ≤ b.cap) (fits : width (m+1) ≤ b.cap)
    (mp : 0 < m) (dp : 0 < d) :
    Feasible b pageCmp (pages H D m d) (panelCost H D) := by
  have s := panelFeasible (H := H) cap fits mp dp
  refine ⟨cap,fits,mp,dp,?_⟩
  intro i lt x y p
  let K : Keys (Sheet H) := ⟨fun s => (s.tape i).key,fun s => panelName (width D) s.tape⟩
  have basic : CanCompare b panelCmp (.pair (.num (width D)) (.num i)) K (panelCost H D) :=
    fun u r => s.compare i lt u.tape r.tape
  have l := prependRun (prependRun (prependRun basic (fun s => width s.step))
    (fun s => width s.height)) Sheet.base
  obtain ⟨n,t,r⟩ := l x.2 y.2 p
  have e := Work.same b p (V.pair (.pair (.num (width D)) (.num i))
    (.pair ((pages H D m d).name x) ((pages H D m d).name y)))
  exact ⟨n,t,(e.L.fork (e.R.L.R.fork e.R.R.R)).use r⟩

def question (a : Nat) (hi : h ≤ H) (le : w ≤ h) (g : Curve) (up : Up g) : Sheet H :=
  ⟨a,h,w,queryPanel hi w g up,hi,le⟩

def hint (C : Game) (dim : h ≤ C.H) (a : Nat) (le : w ≤ h) (X : Nat) : Sheet C.H :=
  ⟨C.N-(a+width h),h,w,guidePanel C dim a w X,dim,le⟩

theorem samePlace {x y : Sheet H} (eq : x.zone = y.zone) (u r : Bool) :
    (pages H D m d).key i (u,x) < (pages H D m d).key i (r,y) ↔
      (x.tape i).key < (y.tape i).key := by
  change x.zone ++ _ < y.zone ++ _ ↔ _
  rw [appendLT (congrArg List.length eq),eq]
  simp [List.lt_irrefl]

theorem thresholdWithAddress {C : Game} {u X : Nat} {g : Curve} (up : Up g)
    (dim : h ≤ C.H) (le : w ≤ h)
    (t : Threshold (panels C.H D m d) (guidePanel C dim a w X) (queryPanel dim w g up) u) :
    Threshold (pages C.H D m d) (false,hint C dim a le X)
      (true,question (C.N-(a+width h)) dim le g up) u := by
  have e : (hint C dim a le X).zone = (question (C.N-(a+width h)) dim le g up).zone := rfl
  intro i p hi
  rw [samePlace e false true,samePlace e.symm true false]
  exact t i p hi

def Coherent (S : Strip) (a : Nat) (f : Curve) :=
  f = (fun _ => 0) ∨ f = id ∨ ∃ x y, f = shifted (S.right x y) a

def Authentic (S : Strip) (x : Sheet H) :=
  ∃ f, Coherent S x.base f ∧ ∃ hf : Up f, x.tape = queryPanel x.dim x.step f hf

variable {S : Strip} {f g : Curve}

theorem Coherent.slope (u : Coherent S a f) : Rising 0 id f := by
  intro i j _ l
  rcases u with rfl|rfl|⟨x,y,rfl⟩
  · simp [l]
  · simp [Nat.add_comm]
  · have t := padded_slope (S.row x) y (Nat.add_le_add_left l a)
    simp only [id,shifted,Strip.right]; omega

theorem Coherent.compatible (u : Coherent S a f) (v : Coherent S a g)
    (hf : Up f) (hg : Up g) : Valley 0 f g ∨ Valley 0 g f := by
  rcases u with rfl|rfl|⟨x,y,rfl⟩
  · exact .inr (Rising.valley (fun p q _ d => by simpa using hg _ _ d))
  · exact .inl v.slope.valley
  rcases v with rfl|rfl|⟨z,w,rfl⟩
  · exact .inl (Rising.valley (fun p q _ d => by simpa using hf _ _ d))
  · exact .inr (Coherent.slope (f := shifted (S.right x y) a) (S := S) (a := a)
      (.inr (.inr ⟨_,_,rfl⟩))).valley
  have crop : ∀ {x z y w : Nat}, z ≤ x →
      Valley 0 (shifted (S.right x y) a) (shifted (S.right z w) a) := by
    intro x z y w l p q i j k _ b c
    exact rightValley S l y w p q (a+i) (a+j) (a+k) (Nat.zero_le _)
      (Nat.add_le_add_left b a) (Nat.add_le_add_left c a)
  rcases Nat.le_total z x with l|l
  · exact .inl (crop l)
  · exact .inr (crop l)

theorem questionLT (a : Nat) (hi : h ≤ H) (le : w ≤ h) (hf : Up f) (hg : Up g) (i : Nat) :
    ((question a hi le f hf).tape i).key < ((question a hi le g hg).tape i).key ↔
      slice f (width h - skip h w i) (width h) < slice g (width h - skip h w i) (width h) := by
  rw [Token.tie (by rfl) (by rfl)]
  change _ ∨ (_ ∧ (0:Nat) < 0) ↔ _
  simp only [Nat.lt_irrefl,and_false,or_false]; rfl

theorem sameTurns (a : Nat) (hi : h ≤ H) (le : w ≤ h) (hf : Up f) (hg : Up g)
    (val : Valley 0 f g) :
    turns (pages H D m d) (true,question a hi le f hf) (true,question a hi le g hg) := by
  have eq : (question a hi le f hf).zone = (question a hi le g hg).zone := rfl
  intro i j l _ t u
  have key := (samePlace eq true true).mp t
  have jump := (questionLT a hi le hf hg i).mp key
  have down := (lexDrop hf hg val (Nat.sub_le _ _)).mp jump
  have wide := down.extend val (Nat.sub_le_sub_left (skip_mono h w (Nat.le_of_lt l)) _)
  exact List.not_le.mpr ((samePlace eq.symm true true).mp u)
    (List.le_of_lt ((questionLT a hi le hf hg j).mpr
      ((lexDrop hf hg val (Nat.sub_le _ _)).mpr wide)))

theorem turnEither {x y : Sheet H} (s : Authentic S x) (t : Authentic S y) :
    turns (pages H D m d) (true,x) (true,y) ∨ turns (pages H D m d) (true,y) (true,x) := by
  by_cases eq : x.zone = y.zone
  · obtain ⟨a,h,w,b,l,u⟩ := x
    obtain ⟨c,z,r,e,p,q⟩ := y
    simp only [Sheet.zone,List.cons.injEq] at eq
    obtain ⟨rfl,sh,sw,_⟩ := eq
    obtain rfl := width_inj sh
    obtain rfl := width_inj sw
    simp only [Authentic] at s t
    obtain ⟨f,v,hf,eb⟩ := s
    obtain ⟨g,z,hg,ee⟩ := t
    change b = queryPanel l w f hf at eb
    change e = queryPanel p w g hg at ee
    subst b e
    exact (v.compatible z hf hg).imp (sameTurns a l u hf hg) (sameTurns a l u hg hf)
  left
  intro i j _ _ t u
  have l : x.zone.length = y.zone.length := rfl
  have e := ((appendLT l).mp t).resolve_right (fun r => eq r.1)
  have q := ((appendLT l.symm).mp u).resolve_right (fun r => eq r.1.symm)
  exact List.not_le.mpr e (List.le_of_lt q)

def marksOf (q : Bool) (xs : List (Sheet H)) := xs.map (fun x => (q,x))

theorem markedName (xs : List (Sheet H)) (q : Bool) :
    line ((pages H D m d).name) (marksOf q xs) =
      line (if q then userName (width D) else guideName (width D)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change V.pair ((pages H D m d).name (q,x)) _ = V.pair _ _
    unfold marksOf at ih
    rw [ih]
    cases q <;> rfl

theorem separatedPages {xs ys : List (Sheet H)} (s : ∀ x ∈ ys, Authentic S x) :
    Separated (pages H D m d) (marksOf false xs ++ marksOf true ys) := by
  have get : ∀ x ∈ marksOf false xs ++ marksOf true ys,
      flagged (pages H D m d) x → x.1 = true ∧ Authentic S x.2 := by
    intro x h t
    rcases List.mem_append.mp h with u|u
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp u
      contradiction
    obtain ⟨x,memQ,rfl⟩ := List.mem_map.mp u
    exact ⟨rfl,s x memQ⟩
  rintro ⟨a,x⟩ h t ⟨b,y⟩ g m
  obtain ⟨rfl,l⟩ := get _ h t
  obtain ⟨rfl,r⟩ := get _ g m
  exact turnEither l r

def writeCell (flag a size step data : Code) := flag.fork (a.fork (size.fork (step.fork data)))

def trueFlag := (lit 0).fork (lit 0)

def makeHint :=
  let h := arg.L.L.L
  let a := arg.L.R.R
  let N := arg.L.R.L.L.R
  writeCell (lit 0) (N.minus (a.plus h)) h arg.L.L.R leftPanel

theorem hintRun {C : Game} {e X : Nat} (ok : Inspect b C v j) (row : X < C.N)
    (s : Window C e a h) (le : w ≤ h) (D : Nat) (p : Code) :
    Work b p makeHint (panelG C v D a h w X)
      (guideName (width D) (hint C s.height a le X)) (enumCost (width D) (guideUnit C.H j)) := by
  have t := Work.same b p (panelG C v D a h w X)
  have sum := t.L.R.R.plus t.L.L.L (Nat.le_trans s.top (Nat.le_trans (Nat.le_succ _) ok.cap))
  have pos := t.L.R.L.L.R.minus sum
  exact Work.weaken (Work.zero.fork (pos.fork (t.L.L.L.fork
    (t.L.L.R.fork (guidePanelRun ok row s le D p))))) (by omega)

/-- The middle field is used for the stored calls that produce a panel
from a tree. The other two lists are the exact search objects. -/
structure Archive (H : Nat) where
  guides : List (Sheet H)
  plain : List (Panel H)
  queries : List (Sheet H)

def Archive.objects (ys : Archive H) :=
  marksOf false ys.guides ++ marksOf true ys.queries

def HasQuery (D : Nat) (ys : List (Sheet H)) (x : Sheet H) :=
  ∃ y ∈ ys, userName (width D) y = userName (width D) x

def InPlace (ys : Archive H) (D : Nat) (g : Curve) :=
  ∀ a h w, ∀ hi : h ≤ H, ∀ le : w ≤ h, aligned (width h) a → a+width h ≤ width H →
    ∀ hg : Up g, ∀ y ∈ ys.guides, y.zone = [a,width h,width w] →
      HasQuery D ys.queries (question a hi le (shifted g a) (shifted_up hg a))

theorem stepBound (h e D : Nat) (he : e ≤ h) : branchHeight h e D ≤ h := by
  unfold branchHeight; omega

end RangeLIS.Blocks

/-!
Accessing panels through representatives. A handle identifies everything
used by the comparison, even if its curve has many mathematical descriptions.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type} {F : Features α} {b : Budget} {cmp p : Code} {xs : List α}
  {i j z u H h w a e X D : Nat}

def Listed (F : Features α) (xs : List α) (x : α) :=
  ∃ y ∈ xs, F.name y = F.name x

theorem Feasible.transfer (f : Feasible b cmp F j) {x y x' y' : α} (hi : i < F.count)
    (a : F.name x' = F.name x) (d : F.name y' = F.name y) (lt : F.key i x < F.key i y) :
    F.key i x' < F.key i y' := by
  obtain ⟨k,t,r⟩ := f.compare i hi x y arg
  obtain ⟨l,q,s⟩ := f.compare i hi x' y' arg
  change Work _ _ _ (.pair _ (.pair (F.name x') (F.name y'))) _ _ at s
  rw [a,d] at s
  have eq : k = l := V.num.inj (r.unique s)
  exact q.mp (eq ▸ t.mpr lt)

theorem availableAs (f : Feasible b cmp F j) (size : 1 < F.count)
    (run : Available b cmp F xs z) {x y : α} (hx : Listed F xs x) (hy : Listed F xs y)
    (flag : flagged F y) (hu : u < F.count) (th : Threshold F x y u) (p : Code) :
    Work b p (startSearch cmp) (searchAsk F xs x y) (.num u) z := by
  obtain ⟨x',hx',a⟩ := hx
  obtain ⟨y',hy',c⟩ := hy
  have f' : Threshold F x' y' u := by
    intro i ip hi
    rcases th i ip hi with k|k
    · exact .inl ⟨k.1,f.transfer hi a c k.2⟩
    · exact .inr ⟨k.1,f.transfer hi c a k.2⟩
  have ne : x' ≠ y' := fun eq => f'.ne (by decide : 0 < 1) size (congrArg (F.key 1) eq)
  have sy : flagged F y' := by unfold flagged; rw [c]; exact flag
  have r := run _ hx' _ hy' sy ne _ hu f' p
  unfold searchAsk at *
  rw [a,c] at r; exact r

def HasPanel (H D : Nat) (xs : List (Panel H)) (x : Panel H) :=
  ∃ y ∈ xs, panelName (width D) y = panelName (width D) x

def StoredGuides (b : Budget) (C : Game) (v : V) (D e X : Nat) (xs : List (Sheet C.H)) :=
  ∀ a h, ∀ s : Window C e a h, e < h →
    let w := branchHeight h e D
    let G := hint C s.height a (stepBound h e D s.floor) X
    G ∈ xs ∧ ∀ p, Wire b p makeHint (panelG C v D a h w X) (guideName (width D) G)

def StoredWords (b : Budget) (H D : Nat) (xs : List (Panel H)) (g : Curve) :=
  ∀ a h w, ∀ hi : h ≤ H, w ≤ h → aligned (width h) a → a+width h ≤ width H →
    ∀ hg : Up g,
    let G := queryPanel hi w (shifted g a) (shifted_up hg a)
    HasPanel H D xs G ∧ ∀ p, Wire b p rightPanel (panelR D h w (shifted g a)) (panelName (width D) G)

theorem StoredGuides.grow {C : Game} {v : V} {xs ys : List (Sheet C.H)}
    (s : StoredGuides b C v D e X xs) (m : xs ⊆ ys) :
    StoredGuides b C v D e X ys := by
  intro a h w l
  obtain ⟨t,u⟩ := s _ _ w l
  exact ⟨m t,u⟩

theorem StoredWords.grow {g : Curve} {xs ys : List (Panel H)}
    (s : StoredWords b H D xs g) (m : ∀ g, HasPanel H D xs g → HasPanel H D ys g) :
    StoredWords b H D ys g := by
  intro a h w hi lo al top up
  obtain ⟨t,u⟩ := s _ _ _ hi lo al top up
  exact ⟨m _ t,u⟩

def cropArg (H u h a : Nat) (g : Curve) :=
  V.pair (scaleInfo H u (surface H g)) (.pair (.num (width h)) (.num a))

def Crops (b : Budget) (crop : Code) (H u : Nat) (g : Curve) (k : Nat) :=
  ∀ a h, h ≤ H → aligned (width h) a → a+width h ≤ width H → ∀ p,
    Work b p crop (cropArg H u h a g) (tab h 0 (shifted g a)) k

variable {crop : Code} {C : Game} {x y m d k t : Nat} {v B : V}
  {gs rs : List Curve} {ys : Archive C.H}

structure FrameData (b : Budget) (C : Game) (D m d e X x y u : Nat)
    (v B : V) (gs rs : List Curve) (ys : Archive C.H) (crop : Code) (k t : Nat) : Prop where
  data : Directions b C e X x y u v B gs rs
  fast : Feasible b pageCmp (pages C.H D m d) (panelCost C.H D)
  wide : 0 < D
  ready : Available b pageCmp (pages C.H D m d) ys.objects t
  guides : StoredGuides b C v D e X ys.guides
  right : StoredWords b C.H D ys.plain (C.G x y)
  places : InPlace ys D (C.G x y)
  read : Crops b crop C.H u (C.G x y) k

def nextWidth := (arg.R.R.R.quot arg.L.L.R.L).larger arg.R.L

def pairInput (crop : Code) :=
  let root := arg.L
  let count := root.L.R.L
  let N := root.L.L.L
  let a := arg.R.R.L
  let h := arg.R.R.R
  let span := h.fork nextWidth
  let s := N.minus (a.plus h)
  let sub := ((root.L.L.fork root.L.R.R).fork (h.fork s)).seq crop
  let g := ((span.fork (root.R.L.fork a)).fork count).seq makeHint
  let q := ((span.fork sub).fork count).seq rightPanel
  let tagged := writeCell trueFlag s h nextWidth q
  root.R.R.L.fork (g.fork tagged)

def frameContext (C : Game) (D m d u X x y : Nat) (v B : V) (ys : Archive C.H) :=
  station C D u X x y v ((pages C.H D m d).request ys.objects) B

def getStart (crop : Code) :=
  let run := (pairInput crop).seq (startSearch pageCmp)
  let atIndex := skipCode arg.R.R.R.R (arg.R.seq nextWidth) arg.L
  let loc := arg.R.R.R.L.plus atIndex
  run.keep ((loc.fork (arg.R.seq nextWidth)).fork arg.R.L)

def getFrame (crop : Code) := (getStart crop).seq twoDirections

def frameTime (H u k t : Nat) := k + t + (exactTime H u + exactTime H u)

theorem nextWidthRun (C : Game) (D u X x y e a h : Nat) (v R B : V) (p : Code) :
    Wire b p nextWidth (windowArgs (station C D u X x y v R B) e a h)
      (.num (width (branchHeight h e D))) := by
  have r := Work.same b p (windowArgs (station C D u X x y v R B) e a h)
  exact ((r.R.R.R.quot r.L.L.R.L).larger r.R.L).out (congrArg V.num (branch_width h e D))

theorem FrameData.pick (l : FrameData b C D m d e X x y u v B gs rs ys crop k t)
    (s : Window C e a h) (more : e < h) (p : Code) :
    let w := branchHeight h e D
    ∃ i, Brackets C x y X a h w i ∧
      Work b p (getStart crop) (windowArgs (frameContext C D m d u X x y v B ys) e a h)
        (towardArgs (frameContext C D m d u X x y v B ys) (boundary a h w i) w) (k+t) := by
  let F := pages C.H D m d
  let ctx := frameContext C D m d u X x y v B ys
  let A := windowArgs ctx e a h
  let Q := C.N-(a+width h)
  let w := branchHeight h e D
  have le : w ≤ h := by unfold w branchHeight; omega
  have room : h-w ≤ D := by unfold w branchHeight; omega
  have z : Q+width h ≤ width C.H := by
    change Q+width h ≤ C.N; have := s.top; unfold Q; omega
  have up : Up (C.G x y) := padded_up _ _
  obtain ⟨gl,stored⟩ := l.guides a h s more
  obtain ⟨_,query⟩ := l.right Q h w s.height le s.back z up
  have equal : tab h 0 (shifted (C.G x y) Q) = tab h 0 (queryPart C a h x y) := rfl
  obtain ⟨_,i,hi,th,br⟩ := windowThreshold s l.data.row y le room m d (shifted_up up Q) equal
  have wide : 1 < F.count := width_lt l.wide
  let T := hint C s.height a le X
  let G := question Q s.height le (shifted (C.G x y) Q) (shifted_up up Q)
  have sh : Listed F ys.objects (false,T) :=
    ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨T,gl,rfl⟩)),rfl⟩
  obtain ⟨t,mem,eq⟩ := l.places Q h w s.height le s.back z up T gl rfl
  have sq : Listed F ys.objects (true,G) :=
    ⟨_,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,mem,rfl⟩)),eq⟩
  have find := availableAs l.fast wide l.ready sh sq rfl hi
    (thresholdWithAddress (shifted_up up Q) s.height le th) p
  have r := Work.same b p A
  have next := nextWidthRun (b := b) C D u X x y e a h v (F.request ys.objects) B p
  have n := r.L.L.R.L
  have span := r.R.R.R.fork next
  have sum := r.R.R.L.plus r.R.R.R (Nat.le_trans s.top l.data.cap)
  have off := r.L.L.L.L.minus sum
  have sub := ((r.L.L.L.fork r.L.L.R.R).fork (r.R.R.R.fork off)).use (l.read Q h s.height s.back z p)
  have L := ((span.fork (r.L.R.L.fork r.R.R.L)).fork n).use (stored p)
  have R := ((span.fork sub).fork n).seq (query p)
  have flag : Wire b p trueFlag A (badge true) := Work.zero.fork Work.zero
  have tagged := flag.fork (off.fork (r.R.R.R.fork (next.fork R)))
  have step : Work b p (pairInput crop) A
      (searchAsk F ys.objects (false,T) (true,G)) k :=
    Work.weaken (r.L.R.R.L.fork (L.fork tagged)) (by omega)
  have b0 := Work.same b p (V.pair (.num i) A)
  have widthW := b0.R.use next
  have hCap := Nat.le_trans (width_mono s.height) l.data.cap
  have idx := skipRun b0.R.R.R.R widthW b0.L hCap l.data.one le
  have hle := skip_bound le i
  have large := Nat.le_trans s.top l.data.cap
  have loc := b0.R.R.R.L.plus idx (show boundary a h w i ≤ b.cap by unfold boundary; omega)
  exact ⟨i,br,(step.seq find).keep ((loc.fork widthW).fork b0.R.L)⟩

theorem FrameData.frames (l : FrameData b C D m d e X x y u v B gs rs ys crop k t) :
    Frames b (getFrame crop) C D e x y X (frameContext C D m d u X x y v B ys)
      (frameTime C.H u k t) := by
  intro a h s more p
  let w := branchHeight h e D
  obtain ⟨i,br,run⟩ := l.pick s more p
  have le : w ≤ h := by unfold w branchHeight; omega
  have next := s.child (Nat.le_max_left _ _) le i
  obtain ⟨m1,m2,lq,rq,f⟩ := l.data.pair next D ((pages C.H D m d).request ys.objects) p
  exact ⟨i,m1,m2,br,lq,rq,run.seq f⟩

end RangeLIS.Blocks
