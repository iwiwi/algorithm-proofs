module

public import RangeLIS.Witnesses

@[expose] public section

/-!
Fast lookups with right profiles assembled from pieces and precomputed directions.
-/

namespace RangeLIS.Fast
open Code

/-! Locate the boundary of the two strings in an ordinary splice.
The first unequal jump of the lower group and the combined profile
is the first jump taken from the upper group. -/

def siteBody : Code :=
  let l := arg.L.L
  let r := arg.L.R
  let m := arg.R.quot (lit 2)
  let a := ((l.R.L.fork r.R.L).fork m).seq .again
  let c := ((l.R.R.fork r.R.R).fork m).seq .again
  .test (l.equal r) arg.R
    (.test l.R.tag (.test (l.R.L.equal r.R.L) (m.plus c) a) (lit 0))

def site := Code.fn siteBody
def siteIn (d s : Nat) (f g : Curve) :=
  V.pair (.pair (tab d s f) (tab d s g)) (.num (width d))

structure SamePrefix (s d i : Nat) (f g : Curve) : Prop where
  top : i ≤ width d
  eql : ∀ j, s ≤ j → j ≤ s+i → f j = g j
  max : i < width d → f (s+i+1) ≠ g (s+i+1)

variable {b : Budget} {H d i j a s u t : Nat} {f g : Curve} {p : Code}

theorem SamePrefix.short (e : SamePrefix s d i f g) (ne : tab d s f ≠ tab d s g) : i < width d := by
  have h := e.top
  exact Nat.lt_of_not_le (fun l => ne (tab_congr fun x a c => e.eql x a (by omega)))

theorem eqOfTab (hf : Up f) (hg : Up g) (z : f s = g s) (eq : tab d s f = tab d s g) :
    ∀ j, s ≤ j → j ≤ s+width d → f j = g j := by
  intro i a c
  have := alike_of_tab hf hg eq i a c
  omega

theorem siteRun (hp : 2 ≤ b.cap) (cap : width d ≤ b.cap)
    (hf : Up f) (hg : Up g) (z : f s = g s) (p : Code) :
    ∃ i, SamePrefix s d i f g ∧ Work b p site (siteIn d s f g) (.num i) (d+1) := by
  induction d generalizing s with
  | zero =>
    have e := Work.same b siteBody (siteIn 0 s f g)
    by_cases eq : tab 0 s f = tab 0 s g
    · exact ⟨_,⟨Nat.le_refl _,eqOfTab hf hg z eq,fun lt => by omega⟩,
        Work.enter (e.L.L.equal e.L.R eq e.R)⟩
    refine ⟨0,⟨Nat.zero_le _,fun j a c => by rw [show j=s by omega,z],?_⟩,
      Work.enter (e.L.L.different e.L.R eq (e.L.L.R.atom Work.zero))⟩
    intro _ same
    apply eq
    apply tab_congr
    intro i si hi
    rw [width_zero] at hi
    rcases Nat.eq_or_lt_of_le si with rfl|lt
    · exact z
    rw [show i=s+0+1 by omega]
    exact same
  | succ d ih =>
    have e := Work.same b siteBody (siteIn (d+1) s f g)
    by_cases eq : tab (d+1) s f = tab (d+1) s g
    · exact ⟨_,⟨Nat.le_refl _,eqOfTab hf hg z eq,fun lt => by omega⟩,
        (Work.enter (e.L.L.equal e.L.R eq e.R)).weaken (by omega)⟩
    have wh := width_next d
    have m := (e.R.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    by_cases left : tab d s f = tab d s g
    · have same := eqOfTab hf hg z left
      obtain ⟨i,t,run⟩ := ih (by omega) (same _ (Nat.le_add_right ..) (Nat.le_refl _))
      have bd := t.top
      have r := ((e.L.L.R.R.fork e.L.R.R.R).fork m).use run.again
      refine ⟨width d+i,⟨by omega,?_,?_⟩,(Work.enter (e.L.L.different e.L.R eq
        (e.L.L.R.node (e.L.L.R.L.equal e.L.R.R.L left (m.sum r (by omega)))))).weaken (by omega)⟩
      · intro j lo hi
        rcases Nat.le_total j (s+width d) with low|high
        · exact same j lo low
        exact t.eql _ high (by omega)
      · intro lt
        rw [←Nat.add_assoc]
        exact t.max (by omega)
    · obtain ⟨i,t,run⟩ := ih (by omega) z
      have lt := t.short left
      have r := ((e.L.L.R.L.fork e.L.R.R.L).fork m).use run.again
      exact ⟨i,⟨by omega,t.eql,fun _ => t.max lt⟩,Work.enter (e.L.L.different e.L.R eq
        (e.L.L.R.node (e.L.L.R.L.different e.L.R.R.L left r)))⟩

def withFloor (a : Nat) (f : Curve) : Curve := fun j => min j a + f j

structure Seam (H i : Nat) (f g z : Curve) : Prop where
  top : i ≤ width H
  before : Alike f z 0 i
  after : Alike g z i (width H)

theorem spliceSeam {w : List Nat} (first : a ≤ s)
    (sm : s ≤ t) (mr : t ≤ u)
    (pre : SamePrefix 0 H i (env w s t) (env w s u)) :
    Seam H i (withFloor a (env w s t)) (env w t u) (withFloor a (env w s u)) := by
  have bd := pre.top
  refine ⟨bd,?_,?_⟩
  · intro j l h
    unfold withFloor
    rw [pre.eql j l (by omega),pre.eql 0 (Nat.le_refl _) (by omega)]
  intro j lo hi
  rcases Nat.lt_or_eq_of_le bd with lt|rfl
  · have ne := pre.max lt
    have old := pre.eql i (by omega) (by omega)
    rw [Nat.zero_add,env_split w sm mr] at ne
    have win : env w s t (i+1) < env w t u (i+1) := by omega
    have ai : a ≤ i := by
      by_cases low : i < a
      · rw [env_flat w (show i+1 ≤ t by omega)] at win
        omega
      omega
    have matchAt : env w s u i = env w t u i := by
      have := env_one w t u i
      have := env_up w s t i (i+1) (by omega)
      rw [env_split w sm mr] at old
      rw [env_split w sm mr]
      omega
    unfold withFloor
    rw [Nat.min_eq_right ai,Nat.min_eq_right (by omega : a ≤ j),matchAt]
    rcases Nat.eq_or_lt_of_le lo with rfl|gt
    · omega
    have h := env_cross w s t u _ _ gt win
    rw [env_split w sm mr,Nat.max_eq_right (Nat.le_of_lt h)]
    omega
  · rw [show j = width H by omega]
    omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! A varying profile is represented by a stack of suffix replacements.
Later cuts may supersede earlier ones, in full or in part. -/

def firstPatch (H : Nat) := V.pair (tab H 0 id) (.num 0)

def patch (H : Nat) (g : Curve) (i : Nat) (U : V) :=
  V.pair (tab H 0 g) (.pair (.num i) U)

inductive Patches (H : Nat) (rs : List Curve) : Curve → V → Nat → Prop
  | plain : Patches H rs id (firstPatch H) 0
  | next {g f h i U n} : Patches H rs f U n → Holds H rs g → Up g →
      Seam H i f g h → Patches H rs h (patch H g i U) (n+1)

def patchArgs (H : Nat) (T : V) (f : Curve) (U : V) (a c : Nat) :=
  V.pair (.pair (tab H 0 f) U) (.pair (.pair (.num a) (.num c)) T)

def remaining (start : Code) : Code :=
  ((arg.L.L.fork arg.L.R.L).fork ((start.fork arg.R.L.R).fork arg.R.R)).seq allCompare

def older (stop : Code) : Code :=
  ((arg.L.L.fork arg.L.R.R.R).fork ((arg.R.L.L.fork stop).fork arg.R.R)).seq .again

def patchBody : Code :=
  let a := arg.R.L.L
  let c := arg.R.L.R
  let i := arg.L.R.R.L
  let split := thenCheck (older i) (remaining i)
  .test arg.L.R.R.tag (.test (a.less i) (.test (i.less c) split (older c)) (remaining a))
    (remaining a)

def readPatch := Code.fn patchBody

def wholeCompare (H u : Nat) := (rankDigits+2)*(6*levelCount H u+1)
def patchTime (H u n : Nat) := (n+1)*(wholeCompare H u + 1)

variable {H u a c i j n : Nat} {b : Budget} {gs rs : List Curve}
  {U T z w : V} {f g h q : Curve} {p : Code}

theorem sliceAlike (t : Alike f g i j) (lo : i ≤ a) (_mid : a ≤ c) (hi : c ≤ j) :
    Alike f g a c := fun k l r => t.restrict lo (by omega) k l (by omega)

theorem replaceSecond (fg : CompareJumps f g a c z) (t : Alike g h a c) :
    CompareJumps f h a c z := compareSame fg (fun _ _ _ => rfl) t

theorem directQuery (data : Across b u rankDigits H T f g)
    (pos : 0 < u) (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (lo : a ≤ c) (hi : c ≤ width H)
    (v : V) (i : Nat) (q : Code)
    (wire : Wire b patchBody q (patchArgs H T f (.pair (tab H 0 g) v) i c) (.num a)) :
    ∃ z, CompareJumps f g a c z ∧ Work b patchBody (remaining q)
      (patchArgs H T f (.pair (tab H 0 g) v) i c) z (wholeCompare H u) := by
  obtain ⟨z,eq,w⟩ := data.compare pos one cap lo hi patchBody
  have e := Work.same b patchBody (patchArgs H T f (.pair (tab H 0 g) v) i c)
  have args := (e.L.L.fork e.L.R.L).fork ((wire.fork e.R.L.R).fork e.R.R)
  exact ⟨z,eq,(args.use w).weaken (Nat.mul_le_mul_left _ (travel_hi ..))⟩

theorem patchPrices (H u n : Nat) :
    patchTime H u n + wholeCompare H u + 1 = patchTime H u (n+1) := by
  rw [patchTime,patchTime,Nat.succ_mul (n+1)]
  omega

theorem patchRun (book : Searchable b H u gs rs T) (pos : 0 < u)
    (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (known : Holds H gs f) (up : Up f)
    (parts : Patches H rs g U n) (lo : a ≤ c) (hi : c ≤ width H) (p : Code) :
    ∃ z, CompareJumps f g a c z ∧ Work b p readPatch (patchArgs H T f U a c) z (patchTime H u n) := by
  induction parts generalizing c with
  | plain =>
    have e := Work.same b patchBody (patchArgs H T f (firstPatch H) a c)
    have order := book f id known (.inl rfl) up (fun _ _ t => t)
    obtain ⟨z,q,r⟩ := directQuery order pos one cap lo hi (.num 0) a _ e.R.L.L
    rw [patchTime,Nat.one_mul]
    exact ⟨z,q,Work.enter (e.L.R.R.atom r)⟩
  | @next g h F i U n prior hg ug seam ih =>
    have e := Work.same b patchBody (patchArgs H T f (patch H g i U) a c)
    have rest := e.L.L.fork e.L.R.R.R
    have data := book f g known (.inr hg) up ug
    have k := e.L.R.R.L
    have t := patchPrices H u n
    by_cases ax : a < i
    · by_cases xc : i < c
      · obtain ⟨z,l,old⟩ := ih (by omega : a ≤ i) (by omega)
        obtain ⟨y,r,cur⟩ := directQuery data pos one cap (Nat.le_of_lt xc) hi (.pair (.num i) U) a _ k
        have l' := replaceSecond l (sliceAlike seam.before (Nat.zero_le _) (by omega) (Nat.le_refl _))
        have r' := replaceSecond r (sliceAlike seam.after (Nat.le_refl _) (by omega) hi)
        have head := (rest.fork ((e.R.L.L.fork k).fork e.R.R)).use old.again
        obtain ⟨v,rel,run⟩ := CompareAppend l' head (Nat.le_of_lt ax) (Nat.le_of_lt xc) ⟨y,r',cur⟩
        rw [←t]
        exact ⟨_,rel,Work.enter (e.L.R.R.node (e.R.L.L.lt k ax (k.lt e.R.L.R xc run)))⟩
      obtain ⟨z,l,old⟩ := ih lo hi
      have head := (rest.fork ((e.R.L.L.fork e.R.L.R).fork e.R.R)).use old.again
      exact ⟨_,replaceSecond l (sliceAlike seam.before (Nat.zero_le _) lo (by omega)),
        (Work.enter (e.L.R.R.node (e.R.L.L.lt k ax (k.ge e.R.L.R (by omega) head)))).weaken (by omega)⟩
    obtain ⟨y,r,cur⟩ := directQuery data pos one cap lo hi (.pair (.num i) U) a _ e.R.L.L
    exact ⟨_,replaceSecond r (sliceAlike seam.after (by omega) lo hi),
      (Work.enter (e.L.R.R.node (e.R.L.L.ge k (by omega) cur))).weaken (by omega)⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! The same warmed group call advances both a left and a right
search. Its output includes the group and the remaining search. -/

def trunk (H u : Nat) := V.pair (batchData H u) (.pair (.num (width H)) (.num H))
def groupPath (H u : Nat) (w : List Nat) (s d a : Nat) (ctx : V) :=
  V.pair (index H w s d) (.pair (.pair (.num (a-s)) (.num (width d))) (.pair (trunk H u) ctx))

def cursorStep : Code :=
  let off := arg.R.L.L
  let width := arg.R.L.R
  let cfg := arg.R.R.L
  let D := (width.quot cfg.L.L).larger (lit 1)
  let i := (off.quot D).times D
  let data := (arg.L.fork ((width.fork D).fork (i.fork cfg.L.R))).seq takeGroup
  data.L.fork (data.R.fork (((off.minus i).fork D).fork arg.R.R))

def moreGroups := (lit 1).less arg.R.R.L.R

variable {H u s d a i : Nat} {w : List Nat} {rs : List Curve} {b : Budget} {ctx : V}

structure Advance (H u : Nat) (w : List Nat) (s d a i : Nat) (rs : List Curve)
    (b : Budget) (ctx : V) : Prop where
  lo : s+i ≤ a
  hi : a < s+i+step d u
  top : s+i+step d u ≤ s+width d
  known : Holds H rs (Fast.band w s d u i)
  child : Offered b H u rs w (s+i) (d-u)
  call : ∀ p, Wire b p cursorStep (groupPath H u w s d a ctx)
    (.pair (tab H 0 (Fast.band w s d u i)) (groupPath H u w (s+i) (d-u) a ctx))

theorem advance (one : 1 ≤ b.cap) (cap : width d ≤ b.cap) (lo : s ≤ a) (hi : a < s+width d)
    (hot : Offered b H u rs w s d) (ctx : V) :
    ∃ i, Advance H u w s d a i rs b ctx := by
  let i := baseAt (step d u) (a-s)
  obtain ⟨al,l,r⟩ := at_bounds (step_pos d u) (a-s)
  have h : i+step d u ≤ width d := al.next (end_aligned ..) (by omega)
  obtain ⟨known,call⟩ := hot.here i al h
  refine ⟨i,by unfold i; omega,by unfold i; omega,by omega,known,hot.child al h,?_⟩
  intro p
  have e := Work.same b p (groupPath H u w s d a ctx)
  have w' := e.R.L.R
  have D := ((w'.quot e.R.R.L.L.L).larger (Work.lit one)).out (congrArg V.num (stepDiv d u))
  have v := (e.R.L.L.quot D).times D (by change i ≤ b.cap; omega)
  have argm := e.L.fork ((w'.fork D).fork (v.fork e.R.R.L.L.R))
  have z := argm.use (call p)
  have k := (e.R.L.L.minus v).out (congrArg V.num (show a-s-i=a-(s+i) by omega))
  exact z.L.fork (z.R.fork ((k.fork D).fork e.R.R))

theorem Advance.last (h : Advance H u w s d a i rs b ctx) (stop : d ≤ u) :
    band w s d u i = env w a (s+width d) := by
  have e : step d u = 1 := by rw [step,show d-u=0 by omega,width_zero]
  have := h.lo
  have := h.hi
  rw [band,lower,skip,ite_eq_left stop,show s+i+0=a by omega]

theorem Advance.next (_h : Advance H u w s d a i rs b ctx) (go : u < d) :
    band w s d u i = env w (s+i+width (d-u)) (s+width d) := by
  rw [band,lower,skip,ite_eq_right (by omega : ¬d ≤ u)]
  rfl

theorem Advance.test (one : 1 ≤ b.cap) (_h : Advance H u w s d a i rs b ctx) (p : Code) :
    Tests b p moreGroups (.pair (tab H 0 (band w s d u i))
      (groupPath H u w (s+i) (d-u) a ctx)) (u < d) 0 := by
  have e := Work.same b p (V.pair (tab H 0 (band w s d u i)) (groupPath H u w (s+i) (d-u) a ctx))
  obtain ⟨v,lt,q⟩ := (Work.lit one).testLT e.R.R.L.R
  refine ⟨v,lt.trans ?_,q⟩
  constructor
  · intro g
    by_cases le : d ≤ u
    · rw [show d-u=0 by omega,width_zero] at g
      omega
    omega
  · intro go
    exact width_mono (by omega : 1 ≤ d-u)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def attachPatch : Code :=
  let f := arg.R.L.L
  let current := arg.R.R.L
  let N := arg.R.R.R.R.R.L.R.L
  let cut := ((f.fork arg.L).fork N).seq site
  arg.L.fork (current.fork (cut.fork arg.R.L.R))

def mergePatch : Code :=
  ((arg.L.L.fork arg.R.L).seq combineCode).keep attachPatch

def profileBody : Code :=
  let tail := (arg.R.seq .again).keep mergePatch
  let first := arg.L.fork (arg.L.fork arg.R.R.R.R)
  cursorStep.seq (.test moreGroups tail first)

def profile := Code.fn profileBody

def patchCtx (H a : Nat) := V.pair (.num a) (firstPatch H)
def packedRight (H : Nat) (g : Curve) (T : V) := V.pair (tab H 0 g) T

def profileSteps (H u d : Nat) := levelCount d u * (2*(H+1)+1)
def rightResult (H : Nat) (w : List Nat) (a r : Nat) (T : V) :=
  packedRight H (env w a r) T

variable {H u s d a i j r t n : Nat} {w : List Nat} {rs : List Curve} {b : Budget}
  {ctx T : V} {p : Code}

theorem firstSeam (w : List Nat) (a r : Nat) (hi : a ≤ width H) :
    Seam H a id (env w a r) (withFloor a (env w a r)) := by
  refine ⟨hi,?_,?_⟩
  · intro j _ up
    simp [withFloor,env_flat w up,env_flat w (Nat.zero_le a),Nat.min_eq_left up]
  · intro j lo _
    simp only [withFloor,Nat.min_eq_right lo,Nat.min_self]; omega

theorem patchMerge (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (lo : a ≤ t) (hi : t ≤ r) (parts : Patches H rs (withFloor a (env w a t)) T n)
    (ready : Holds H rs (env w t r)) (s d u : Nat) (p : Code) :
    let after := V.pair (tab H 0 (env w t r)) (groupPath H u w s d a (patchCtx H a))
    ∃ V', Patches H rs (withFloor a (env w a r)) V' (n+1) ∧
      Work b p mergePatch (.pair (rightResult H w a t T) after) (rightResult H w a r V')
        ((H+1)+(H+1)) := by
  obtain ⟨i,pre,find⟩ := siteRun hp cap (env_up w a t) (env_up w a r)
    (s := 0) (by rw [env_zero,env_zero]) p
  let z := V.pair (tab H 0 (env w t r)) (groupPath H u w s d a (patchCtx H a))
  let x := V.pair (rightResult H w a t T) z
  have e := Work.same b p x
  have m := (e.L.L.fork e.R.L).use (append_summary (H := H) len lo hi p)
  have v := Work.same b p (.pair (tab H 0 (env w a r)) x)
  have cut := ((v.R.L.L.fork v.L).fork v.R.R.R.R.R.L.R.L).use find
  have g := v.L.fork (v.R.R.L.fork (cut.fork v.R.L.R))
  exact ⟨_,.next parts ready (env_up _ _ _) (spliceSeam (Nat.le_refl _) lo hi pre),
    (m.keep g).weaken (by omega)⟩

theorem profileRun {s d : Nat} (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (pos : 0 < u) (lo : s ≤ a) (hi : a < s+width d) (top : s+width d ≤ width H)
    (hot : Offered b H u rs w s d) (p : Code) :
    ∃ T n, n ≤ levelCount d u ∧ Patches H rs (withFloor a (env w a (s+width d))) T n ∧
      Work b p profile (groupPath H u w s d a (patchCtx H a))
        (rightResult H w a (s+width d) T) (profileSteps H u d) := by
  have one : 1 ≤ b.cap := by omega
  obtain ⟨i,go⟩ := advance one (by omega) lo hi hot (patchCtx H a)
  let cur := groupPath H u w (s+i) (d-u) a (patchCtx H a)
  have test := go.test one profileBody
  have known := go.known
  have z := go.call profileBody
  rcases Nat.lt_or_ge u d with more|stop
  · obtain ⟨T,n,sz,parts,run⟩ := profileRun (d := d-u) hp cap len pos go.lo go.hi
      (Nat.le_trans go.top top) go.child profileBody
    have a' := go.hi
    have e := go.next more
    rw [e] at known z test
    have v := Work.same b profileBody (V.pair (tab H 0 (env w (s+i+width (d-u)) (s+width d))) cur)
    obtain ⟨W,valid,m⟩ := patchMerge hp cap len (Nat.le_of_lt a') go.top parts known (s+i) (d-u) u profileBody
    have h := count_fewer pos more
    refine ⟨W,n+1,by omega,valid,?_⟩
    exact (Work.enter (z.use (test.onWire more ((v.R.use run.again).keep m)))).weaken
      (by unfold profileSteps; rw [←h,Nat.succ_mul (levelCount (d-u) u)]; omega)
  · have e := go.last stop
    rw [e] at known z test
    have v := Work.same b profileBody (V.pair (tab H 0 (env w a (s+width d))) cur)
    have small : 1 ≤ levelCount d u := Nat.succ_pos _
    have cost := Nat.mul_le_mul_right (2*(H+1)+1) small
    refine ⟨_,1,small,.next .plain known (env_up _ _ _) (firstSeam w a _ (by omega)),?_⟩
    exact (Work.enter (z.use (test.offWire (Nat.not_lt.mpr stop)
      (v.L.fork (v.L.fork v.R.R.R.R))))).weaken (by unfold profileSteps; omega)
termination_by d
decreasing_by omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def dossier (H u : Nat) (D T W : V) :=
  V.pair D (.pair (.pair (.num (width H)) (.num (width u))) (.pair T W))

def aimTime (H u : Nat) := patchTime H u (levelCount H u)

def direction : Code :=
  let N := arg.R.R.L.L
  let fromT := (N.minus (lit 1)).minus arg.L.L
  let pair := arg.L.R.fork arg.R.R.R.R
  (pair.fork ((fromT.fork N).fork arg.R.R.R.L)).seq readPatch.L

def Brief (b : Budget) (H u : Nat) (gs : List Curve) (E : V) (g : Curve) :=
  Displays b H E.left g ∧ E.right.left = .pair (.num (width H)) (.num (width u)) ∧
    ∀ f, Holds H gs f → Up f → ∀ t p, ∃ z,
      CompareJumps f g (width H-1-t) (width H) z ∧
      Work b p direction (.pair (beacon H t f) E) (.num z.left.read) (aimTime H u)

def Directed (b : Budget) (H u : Nat) (gs : List Curve) (P : FieldOfScores) (G : RightField)
    (l r : Nat) :=
  ∀ (x X y Y : Nat) (E : V), x ≤ X → Brief b H u gs E (G x y) → Holds H gs (G X Y) →
    ∀ p, ∃ i, Aims i (leader P l r X Y) (leader P l r x y) ∧
      Work b p direction (.pair (beacon H (leader P l r X Y) (G X Y)) E)
        (.num i) (aimTime H u)

variable {b : Budget} {H u l r n : Nat} {S : Strip} {f g : Curve} {gs rs : List Curve}
  {T W D : V}

theorem brief (book : Searchable b H u gs rs T) (pos : 0 < u) (cap : width H ≤ b.cap)
    (view : Displays b H D g) (patches : Patches H rs g W n) (size : n ≤ levelCount H u) :
    Brief b H u gs (dossier H u D T W) g := by
  refine ⟨view,rfl,?_⟩
  intro f m hf t p
  have one : 1 ≤ b.cap := by have := view.2; omega
  obtain ⟨z,c,run⟩ := patchRun book pos one cap m hf patches
    (show width H-1-t ≤ width H by omega) (Nat.le_refl _) p
  have e := Work.same b p (.pair (beacon H t f) (dossier H u D T W))
  have N := e.R.R.L.L
  have left := e.L.R.fork e.R.R.R.R
  have q := (left.fork ((((N.minus (Work.lit one)).minus e.L.L).fork N).fork e.R.R.R.L)).use run.L
  have shape : z.left = .num z.left.read := by cases c <;> rfl
  exact ⟨z,c,(q.out shape).weaken (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))⟩

theorem orient (S : Strip) (f : Curve) (lr : l < r) (hi : r ≤ width H) :
    Directed b H u gs (S.field (width H) f) S.right l r := by
  intro x X y Y E le see saved p
  obtain ⟨a,eq⟩ := S.append le
  have val : Valley 0 (S.right X Y) (S.right x y) := by
    unfold Strip.right
    rw [eq]; exact padded_valley a (S.row x) _ _
  let t := leader (S.field (width H) f) l r X Y
  obtain ⟨z,c,run⟩ := see.2.2 _ saved (padded_up _ _) t p
  have h := S.contest (width H) f lr
  exact ⟨_,c.aim val (by omega) hi (h.wins X Y) (h.wins x y),run⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! The accelerated guide walk has the same two-candidate rule. It
uses the prepared fringe and compares stamps against a stack of pieces. -/

def swiftWalkPivot : Code :=
  let data := arg.R
  let c := data.L.L.R.L
  let side := (arg.L.L.fork data.R.R).seq direction
  .test side ((c.L.fork data.L.R).fork data.R) ((c.R.fork arg.L.R).fork data.R)

def swiftWalkBody : Code :=
  let c := arg.L.L.R.L
  let pivot := ((c.L.fork arg.R.R.R.L).fork arg.R.L).seq rapid
  let plain := (c.R.fork arg.L.R).fork arg.R
  let next := Code.test (litUp c.L arg.R.L) (pivot.keep swiftWalkPivot) plain
  .test c.tag (next.seq .again) (arg.L.R.fork arg.L.L.R.R.R)

def swiftWalkCode := Code.fn swiftWalkBody

def swiftCompareSites : Code :=
  .test ((arg.R.R.R.R.L.fork arg.L).seq duelCode) arg.L.R arg.L.L

def swiftConsultPair : Code :=
  let a := (arg.L.L.fork arg.R.R).seq .again
  let c := (arg.L.R.fork arg.R.R).seq .again
  (a.fork c).keep swiftCompareSites

def swiftConsultBody : Code :=
  let walk := ((arg.L.R.fork arg.L.L).fork arg.R).seq swiftWalkCode
  .test arg.L.tag (walk.keep swiftConsultPair) arg.L

def swiftConsultCode := Code.fn swiftConsultBody

def Steers (b : Budget) (u : Nat) (gs : List Curve) (P : FieldOfScores) (G : RightField) (H t l r : Nat) (T : V) : Prop :=
  ∀ x y D, x < width H → y ≤ width H →
    Judges b D.left (P x y) l r (duelCost H) → Brief b H u gs D (G x y) →
    ∀ p, Work b p swiftConsultCode (consultArgs T x D) (.num (leader P l r x y)) t

inductive Tour (b : Budget) (u : Nat) (gs : List Curve) (P : FieldOfScores) (G : RightField) (l r H t : Nat) :
    Nat → Nat → Nat → V → Prop
  | tip {a c i j k T W} : a < c → Epoch P l r (width H) a c i j →
      Witness P G l r H a c W → Supports H gs W → Steers b u gs P G H t a c T →
      Tour b u gs P G l r H t k a c (board i j (.num 0) (.pair W T))
  | fork {a m c i j k L R} : a < m → m < c → Epoch P l r (width H) a c i j →
      QuickFringe b H u L → Tour b u gs P G l r H t k a m L → Tour b u gs P G l r H t k m c R →
      Tour b u gs P G l r H t (k+1) a c (board i j (.pair L R) (.num 0))

variable {P : FieldOfScores} {G : RightField} {l r H t a c x k u : Nat}
  {T D z : V} {gs : List Curve} {b : Budget} {p q f : Code}

theorem Tour.lit (tree : Tour b u gs P G l r H t k a c T)
    (w : Wire b f p z T) (qv : Wire b f q z (.num x)) (hx : x < width H) :
    Tests b f (litUp p q) z (ActiveAt P l r (width H) a c x) 0 := by
  have h : ∃ i j g h, T = board i j g h ∧ Epoch P l r (width H) a c i j := by
    cases tree with
    | tip _ m _ _ _ | fork _ _ m _ _ _ => exact ⟨_,_,_,_,rfl,m⟩
  obtain ⟨i,j,g,h,rfl,ep⟩ := h
  rw [←ep _ hx]
  by_cases lo : x < i
  · refine ⟨0,by unfold InBand; omega,qv.lt w.L.L lo Work.zero⟩
  · obtain ⟨d,eq,s⟩ := qv.testLT w.L.R
    exact ⟨d,by unfold InBand; omega,qv.ge w.L.L (by omega) s⟩

theorem Steers.raise {j : Nat} (h : Steers b u gs P G H t a c T) (le : t ≤ j) :
    Steers b u gs P G H j a c T :=
  fun x y D hx hy J V p => (h x y D hx hy J V p).weaken le

theorem toDirect (h : RangeLIS.Solves P G H t a c (.num a)) :
    Steers b u gs P G H 1 a c (.num a) := by
  intro x y E hx hy J view p
  have old := h b x y E.left hx hy J view.1 p
  have e := Work.same b RangeLIS.consultBody (consultArgs (.num a) x E.left)
  have eq := old.unique (Work.enter (e.L.atom e.L))
  have t := Work.same b swiftConsultBody (consultArgs (.num a) x E)
  exact (Work.enter (t.L.atom t.L)).out eq.symm

end RangeLIS.Fast

/-! A single path finds the rightmost live terminal under a guide node.
Its witness is valid simultaneously for every column of the current row. -/

namespace RangeLIS.Fast
open Code

variable {P : FieldOfScores} {G : RightField} {l r H t a c x k : Nat} {T : V} {gs : List Curve} {m : Nat} {b : Budget}

theorem Tour.edge (tree : Tour b m gs P G l r H t k a c T)
    (hx : x < width H) (live : ActiveAt P l r (width H) a c x) (p : Code) :
    ∃ u v U X Y, a ≤ u ∧ v ≤ c ∧ x ≤ X ∧ InBand u v (leader P l r X Y) ∧
      (∀ y, y ≤ width H → InBand a c (leader P l r x y) → leader P l r x y < v) ∧
      Holds H gs (G X Y) ∧ Steers b m gs P G H t u v U ∧ Work b p edgeCode (.pair T (.num x))
        (.pair (beacon H (leader P l r X Y) (G X Y)) U) (k+1) := by
  induction tree with
  | @tip a c i j k T W _ _ witness supp ready =>
    obtain ⟨X,Y,xX,hit,rfl⟩ := witness _ hx live
    refine ⟨a,c,T,X,Y,Nat.le_refl _,Nat.le_refl _,xX,hit,fun _ _ h => h.2,supp _ _ rfl,ready,?_⟩
    have z := Work.same b edgeBody
      (.pair (board i j (.num 0) (.pair (beacon H (leader P l r X Y) (G X Y)) T)) (.num x))
    exact Work.weaken (Work.enter (z.L.R.L.atom z.L.R.R)) (by omega)
  | @fork a m c i j k L R am mc _ _ lhs rhs il ir =>
    have w := Work.same b edgeBody (.pair (board i j (.pair L R) (.num 0)) (.num x))
    have q := rhs.lit w.L.R.L.R w.R hx
    by_cases busy : ActiveAt P l r (width H) m c x
    · obtain ⟨u,v,U,X,Y,mu,vc,xX,hit,ends,save,ready,run⟩ := ir busy
      refine ⟨u,v,U,X,Y,by omega,vc,xX,hit,?_,save,ready,?_⟩
      · intro y hy inRange
        by_cases my : m ≤ leader P l r x y
        · exact ends y hy ⟨my,inRange.2⟩
        have := hit.1
        have := hit.2
        omega
      · have right := q.onWire (s := arg.L.R.L.L) busy w.L.R.L.R
        exact Work.enter (w.L.R.L.node ((right.fork w.R).use run.again))
    · have remains : ActiveAt P l r (width H) a m x := by
        obtain ⟨y,hy,ok⟩ := live
        exact ⟨y,hy,ok.1,Nat.lt_of_not_ge (fun my => busy ⟨y,hy,my,ok.2⟩)⟩
      obtain ⟨u,v,U,X,Y,au,vm,xX,hit,ends,save,ready,run⟩ := il remains
      refine ⟨u,v,U,X,Y,au,by omega,xX,hit,?_,save,ready,?_⟩
      · intro y hy inRange
        exact ends y hy ⟨inRange.1,Nat.lt_of_not_ge (fun my => busy ⟨y,hy,my,inRange.2⟩)⟩
      · have left := q.offWire (q := arg.L.R.L.R) busy w.L.R.L.L
        exact Work.enter (w.L.R.L.node ((left.fork w.R).use run.again))

end RangeLIS.Fast

/-!
At each step in a guide, the global winner is either in the search
interval or is the result of the one pending solver to its left.
We reason about this result without evaluating the solver on the way
down. We run both solvers only at the end of the search.
-/

namespace RangeLIS.Fast
open Code

def moveFee (H u : Nat) := fringeSteps H u + aimTime H u + 1

def tourSteps (H u k : Nat) := (k+1)*moveFee H u
def tourCost (H u t k : Nat) := tourSteps H u k + (t+t+duelCost H) + 1

theorem tour_succ (H u k : Nat) :
    fringeSteps H u + aimTime H u + tourSteps H u k + 1 ≤ tourSteps H u (k+1) := by
  rw [tourSteps,tourSteps,Nat.succ_mul (k+1)]
  unfold moveFee
  omega

def CoversBest (b : Budget) (D : V) (t l r x z : Nat) (F U : V) :=
  ∃ i j, l ≤ i ∧ i ≤ j ∧ j < r ∧ (z = i ∨ z = j) ∧
    Work b swiftConsultBody swiftConsultCode (consultArgs F x D) (.num i) t ∧
    Work b swiftConsultBody swiftConsultCode (consultArgs U x D) (.num j) t

variable {P : FieldOfScores} {G : RightField} {l r H t a m c x y k : Nat}
  {T F D : V} {u : Nat} {gs : List Curve} {b : Budget}

theorem Tour.walk (tree : Tour b u gs P G l r H t k a c T)
    (h : Contest P l r) (A : Directed b H u gs P G l r)
    (hx : x < width H) (hy : y ≤ width H)
    (J : Judges b D.left (P x y) l r (duelCost H)) (view : Brief b H u gs D (G x y))
    (lo : l ≤ a) (hi : c ≤ r) {i : Nat} (li : l ≤ i) (ia : i ≤ a)
    (alt : leader P l r x y = i ∨ InBand a c (leader P l r x y))
    (pending : Work b swiftConsultBody swiftConsultCode (consultArgs F x D) (.num i) t) :
    ∃ U V, CoversBest b D t l r x (leader P l r x y) U V ∧
      Work b swiftConsultBody swiftWalkCode (walkArgs T F x D) (.pair U V) (tourSteps H u k) := by
  induction tree generalizing i F with
  | @tip a c u v k T W ac _ _ _ ready =>
    let j := leader P a c x y
    have sl : Wins (P x y) a c j := victor_ok _ ac
    have sw := (ready x y D hx hy (J.restrict lo hi) view swiftConsultBody)
    refine ⟨F,T,⟨i,j,li,Nat.le_trans ia sl.mem.1,Nat.lt_of_lt_of_le sl.mem.2 hi,
      alt.imp_right (fun here => ((h.wins x y).shrink lo hi here).unique sl),pending,sw⟩,?_⟩
    have w := Work.same b swiftWalkBody (walkArgs (board u v (.num 0) (.pair W T)) F x D)
    exact Work.weaken (Work.enter (w.L.L.R.L.atom (w.L.R.fork w.L.L.R.R.R)))
      (by unfold tourSteps moveFee; exact Nat.mul_pos (Nat.succ_pos _) (by omega))
  | @fork a m c i0 v k L R am mc _ shortcut lhs rhs il ir =>
    let z := walkArgs (board i0 v (.pair L R) (.num 0)) F x D
    have w := Work.same b swiftWalkBody z
    let kids := arg.L.L.R.L
    have lit := lhs.lit w.L.L.R.L.L w.R.L hx
    have step := tour_succ H u k
    by_cases live : ActiveAt P l r (width H) a m x
    · obtain ⟨s,q,U,X,Y,as',qm,xX,hit,ends,saved,ready,er⟩ :=
        lhs.edge hx live arg
      have warm := shortcut x hx _ _ er swiftWalkBody
      have tag := w.R.R.R.L.out view.2.1
      have pivot := ((w.L.L.R.L.L.fork tag).fork w.R.L).use warm
      let data := V.pair (beacon H (leader P l r X Y) (G X Y)) U
      have d := Work.same b swiftWalkBody (.pair data z)
      obtain ⟨o,dir,aim⟩ := A x X y Y D xX view saved swiftWalkBody
      have cmp := (d.L.L.fork d.R.R.R).use aim
      have ts := hit.1
      have tq := hit.2
      by_cases go : o ≠ 0
      · have left : leader P l r x y = i ∨ InBand a m (leader P l r x y) := by
          exact alt.imp_right (fun h => ⟨h.1,by have := dir.1 go; omega⟩)
        obtain ⟨U',V',ok,run⟩ := il lo (by omega) li ia left pending
        have turn : Work b swiftWalkBody swiftWalkPivot (.pair data z) (walkArgs L F x D) (aimTime H u) := by
          rw [← Nat.add_zero (aimTime H u)]
          exact cmp.yes go ((d.R.L.L.R.L.L.fork d.R.L.R).fork d.R.R)
        have next := lit.onWire (s := (kids.R.fork arg.L.R).fork arg.R) live (pivot.keep turn)
        exact ⟨U',V',ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) step⟩
      · have ge := dir.2 (by omega)
        let j := leader P s q x y
        have sl : Wins (P x y) s q j := victor_ok _ (by omega)
        have newAlt : leader P l r x y = j ∨ InBand m c (leader P l r x y) := by
          have low : a ≤ leader P l r x y := by omega
          have high : leader P l r x y < c := by
            rcases alt with eq|here
            · omega
            exact here.2
          rcases Nat.lt_or_ge (leader P l r x y) m with lt|big
          · have before := ends y hy ⟨low,lt⟩
            exact .inl (((h.wins x y).shrink (by omega) (by omega) ⟨by omega,before⟩).unique sl)
          · exact .inr ⟨big,high⟩
        have pend := ready x y D hx hy (J.restrict (by omega) (by omega)) view swiftConsultBody
        obtain ⟨U',V',ok,run⟩ := ir (by omega) hi
          (Nat.le_trans (by omega) sl.mem.1) (Nat.le_trans (Nat.le_of_lt sl.mem.2) qm) newAlt pend
        have turn : Work b swiftWalkBody swiftWalkPivot (.pair data z) (walkArgs R U x D) (aimTime H u) := by
          rw [← Nat.add_zero (aimTime H u)]
          exact cmp.no (by change o = 0; omega) ((d.R.L.L.R.L.R.fork d.L.R).fork d.R.R)
        have next := lit.onWire (s := (kids.R.fork arg.L.R).fork arg.R) live (pivot.keep turn)
        exact ⟨U',V',ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) step⟩
    · have right : leader P l r x y = i ∨ InBand m c (leader P l r x y) :=
        alt.imp_right fun here => ⟨Nat.le_of_not_lt (fun lt => live ⟨y,hy,here.1,lt⟩),here.2⟩
      obtain ⟨U,V,ok,run⟩ := ir (by omega) hi li (by omega) right pending
      have next := lit.offWire (q := (((kids.L.fork arg.R.R.R.L).fork arg.R.L).seq rapid).keep swiftWalkPivot)
        live ((w.L.L.R.L.R.fork w.L.R).fork w.R)
      exact ⟨U,V,ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) (by omega)⟩

end RangeLIS.Fast

/-! The last two candidates are in increasing order, so a single
score comparison with left priority implements the global tie rule. -/

namespace RangeLIS.Fast
open Code

variable {P : FieldOfScores} {G : RightField} {l r H t x y k : Nat}
  {T U W D : V} {u : Nat} {gs : List Curve} {b : Budget}

theorem CoversBest.finish (candidates : CoversBest b D t l r x (leader P l r x y) U W)
    (h : Contest P l r) (J : Judges b D.left (P x y) l r (duelCost H)) (T : V) :
    Work b swiftConsultBody swiftConsultPair (.pair (.pair U W) (consultArgs T x D))
      (.num (leader P l r x y)) (t+t+duelCost H) := by
  obtain ⟨i,j,li,ij,jr,alt,left,right⟩ := candidates
  have e := Work.same b swiftConsultBody (.pair (.pair U W) (consultArgs T x D))
  have first := (e.L.L.fork e.R.R).use left.again
  have second := (e.L.R.fork e.R.R).use right.again
  have w := Work.same b swiftConsultBody
    (.pair (.pair (.num i) (.num j)) (.pair (.pair U W) (consultArgs T x D)))
  have il : InBand l r i := ⟨li,by omega⟩
  have jl : InBand l r j := ⟨by omega,jr⟩
  obtain ⟨d,cmp,run⟩ := J i j il jl swiftConsultBody
  have test := (w.R.R.R.R.L.fork w.L).use run
  have win := h.wins x y
  apply (first.fork second).keep
  by_cases go : d ≠ 0
  · have eq : leader P l r x y = j := alt.resolve_left (by
      intro e
      have := win.best _ jl
      rw [e] at this
      exact Nat.not_lt_of_le this (cmp.mp go))
    exact test.yes go (w.L.R.out (congrArg V.num eq.symm))
  · have eq : leader P l r x y = i := by
      rcases alt with e|e
      · exact e
      by_cases lt : i < leader P l r x y
      · have := win.tie _ il lt
        rw [e] at this
        exact False.elim (go (cmp.mpr this))
      omega
    exact test.no (by change d = 0; omega) (w.L.L.out (congrArg V.num eq.symm))

theorem Tour.steers (tree : Tour b u gs P G l r H t k l r T)
    (h : Contest P l r) (A : Directed b H u gs P G l r) (pos : 1 ≤ t) :
    Steers b u gs P G H (tourCost H u t k) l r (.pair (.num l) T) := by
  intro x y D hx hy J view p
  have init := Work.same b swiftConsultBody (consultArgs (.num l) x D)
  have pending : Work b swiftConsultBody swiftConsultCode (consultArgs (.num l) x D) (.num l) t :=
    Work.weaken (Work.enter (init.L.atom init.L)) pos
  obtain ⟨F,U,both,run⟩ := tree.walk h A hx hy J view (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (.inr (h.wins x y).mem) pending
  have e := Work.same b swiftConsultBody (consultArgs (.pair (.num l) T) x D)
  have path := ((e.L.R.fork e.L.L).fork e.R).use run
  exact Work.enter (e.L.node (path.keep (both.finish h J _)))

end RangeLIS.Fast

namespace RangeLIS.Fast

/-! Each group takes at most H+2 steps of the guide walk and makes
two calls on earlier groups. -/

def turnToll (H u : Nat) := (H+2)*moveFee H u + duelCost H + 2

def turnFee (H u e : Nat) := turnToll H u * (width e - 1) + 1

def turnPrice (H u k d : Nat) := turnFee H u (level k d+1)

def lowerTurn (H u k d : Nat) := turnFee H u (level k d)

variable {H k d u h t : Nat}

theorem turn_pos (H u k d : Nat) : 1 ≤ turnPrice H u k d := Nat.succ_pos _
theorem lowerTurn_pos (H u k d : Nat) : 1 ≤ lowerTurn H u k d := Nat.succ_pos _

theorem turnFee_mono (H u : Nat) (le : h ≤ d) : turnFee H u h ≤ turnFee H u d :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (width_mono le) 1)) _

theorem turn_group (fits : 2*d ≤ k*(k+1)) (pos : 0 < h) (le : h+stride k d ≤ d) :
    turnPrice H u k h ≤ lowerTurn H u k d := turnFee_mono H u (level_step fits pos le)

theorem turn_limit (hk : k ≤ H+1) (d : Nat) :
    tourCost H u (lowerTurn H u k d) (stride k d) ≤ turnPrice H u k d := by
  have step := stride_le k d
  have m := Nat.mul_le_mul_right (moveFee H u) (by omega : stride k d+1 ≤ H+2)
  have pay : tourSteps H u (stride k d) + duelCost H + 2 ≤ turnToll H u := by
    unfold tourSteps turnToll
    omega
  have ar : width (level k d+1)-1 = (width (level k d)-1)+(width (level k d)-1)+1 := by
    rw [width_next]; have := width_pos (level k d); omega
  rw [tourCost,turnPrice,lowerTurn,turnFee,turnFee,ar,Nat.mul_add _ _ 1,
    Nat.mul_one,Nat.mul_add (turnToll H u)]
  omega

end RangeLIS.Fast

namespace RangeLIS.Fast

/-! Change the costs of all terminal solvers in a guide once both
the jump tables and its witnesses are available. -/

inductive QuickLinked (b : Budget) (H u : Nat) (gs : List Curve) (P : FieldOfScores)
    (G : RightField) (t : Nat) : Nat → Nat → Nat → V → Prop
  | tip {e d s T data} : Steers b u gs P G H t s (s+width d) T →
      (e = 0 ∨ data = .num 0) →
      QuickLinked b H u gs P G t e d s (.pair T data)
  | pair {e d s T A B} : QuickLinked b H u gs P G t e d s A →
      QuickLinked b H u gs P G t e d (s+width d) B →
      QuickLinked b H u gs P G t (e+1) (d+1) s (.pair T (.pair A B))

variable {b : Budget} {H u k t l r e d s : Nat} {gs : List Curve}
  {S : Strip} {P : FieldOfScores} {G : RightField} {T C : V} {f : Curve}

theorem reprice (w : Stitched P G l r H e d s C T)
    (data : QuickLinked b H u gs P G t e d s C)
    (hot : Stocked b H u gs T) :
    Tour b u gs P G l r H t e s (s+width d) T := by
  induction w with
  | @tip e d s T payload W i j stop epoch witness _ =>
    cases hot with
    | tip _ supp =>
      cases data with
      | tip sol _ => exact .tip (by have := width_pos d; omega) epoch witness supp sol
      | pair => simp at stop
  | @fork e d s T A B L R i j epoch _ _ il ir =>
    cases hot with
    | fork _ ls rs =>
      cases data with
      | tip _ stop => simp at stop
      | pair a c =>
        have wh := width_next d
        have := width_pos d
        have gv := ir c rs
        rw [show s+width d+width d = s+width (d+1) by omega] at gv
        exact .fork (by omega) (by omega) epoch ls.fringe (il a ls) gv

def Allocated (b : Budget) (H u k : Nat) (gs : List Curve) (S : Strip) (f : Curve)
    (d s : Nat) (T : V) :=
  ∀ e h, 2*h ≤ k*(k+1) → d+stride k h ≤ h+e →
    QuickLinked b H u gs (S.field (width H) f) S.right (lowerTurn H u k h) e d s T

theorem accelerate (mode : GroupSize H k) (tree : Compiled S H k f d s T)
    (hot : Equipped b H u gs T) (dim : d ≤ H) (bound : s+width d ≤ width H) :
    Steers b u gs (S.field (width H) f) S.right H (turnPrice H u k d) s (s+width d) T.left ∧
    Allocated b H u k gs S f d s T := by
  induction tree with
  | direct ok => exact ⟨(toDirect ok).raise (turn_pos ..),
      fun _ _ _ _ => .tip ((toDirect ok).raise (lowerTurn_pos ..)) (.inr rfl)⟩
  | @pair d s T A B _ glued _ _ il ir =>
    cases hot with
    | pair saved al ar =>
      have wh := width_next d
      have fits := Nat.le_trans (Nat.mul_le_mul_left 2 dim) mode.covers
      have left := (il al (by omega) (by omega)).2
      have right := (ir ar (by omega) (by omega)).2
      have introL : QuickLinked b H u gs (S.field (width H) f) S.right (lowerTurn H u k (d+1))
          (stride k (d+1)) (d+1) s (.pair (.num 0) (.pair A B)) := by
        have pos := stride_pos mode.pos fits
        cases eq : stride k (d+1) with
        | zero => omega
        | succ e => exact .pair (left e _ fits (by omega)) (right e _ fits (by omega))
      have h : s < s+width (d+1) := by have := width_pos (d+1); omega
      have walk := reprice glued introL saved
      have ok := (walk.steers (S.contest _ f h) (orient S f h bound) (lowerTurn_pos ..)).raise
        (turn_limit mode.bound (d+1))
      refine ⟨ok,?_⟩
      intro e h hu le
      cases e with
      | zero => exact .tip (ok.raise (turn_group hu (Nat.succ_pos _) le)) (.inl rfl)
      | succ e => exact .pair (left e _ hu (by omega)) (right e _ hu (by omega))

end RangeLIS.Fast
