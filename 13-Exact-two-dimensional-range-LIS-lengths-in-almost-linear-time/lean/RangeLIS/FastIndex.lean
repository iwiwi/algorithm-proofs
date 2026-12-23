module

public import RangeLIS.Accelerate

@[expose] public section

/-!
Source execution for the accelerated index and its independent query program.
-/

namespace RangeLIS.Fast
open Code

def examineCtx (H u k : Nat) (S : Strip) (v : V) (x a c : Nat) (book T : V) :=
  V.pair (ticket H u k S v)
    (.pair (.pair (.num a) (.num c)) (.pair (.num x)
      (.pair (tab H 0 (S.right x (width H-c))) (.pair book T))))

def examine : Code :=
  let f := arg.L
  let N := arg.R.L.L.L
  let span := N.fork (lit 0)
  let right := arg.R.R.R.R.L
  let data := span.fork (f.fork (N.fork right))
  let build := ((span.fork f).fork arg.R.L.R).seq compileCode
  let all := data.fork (arg.R.L.L.fork arg.R.R.R.R.R)
  let pos := (build.L.fork (arg.R.R.R.L.fork all)).seq swiftConsultCode
  let candidate := (data.fork pos).seq weightCode
  let base := (right.fork ((N.minus arg.R.R.L.L).fork N)).seq readCode
  let y := N.minus arg.R.R.L.R
  (base.minus y).larger (candidate.minus (N.plus y))

def examineCost (H u k : Nat) := turnPrice H u k H + 4*(H+1)

structure Planned (b : Budget) (H u k : Nat) (S : Strip) (v : V) (w : List Nat) (g : Curve)
    (x a c : Nat) (book T : V) (fs gs rs : List Curve) (n : Nat) : Prop where
  ready : Supplied b H S v
  group : GroupSize H k
  jump : 0 < u
  size : w.length ≤ width H
  row : x < width H
  rhs : g = score (S.row x) (width H-c)
  segment : a < c
  top : c ≤ width H
  stored : Searchable b H u gs rs book
  parts : Patches H rs (S.right x (width H-c)) T n
  length : n ≤ levelCount H u
  access : Installed b H u k S v fs gs

variable {H k u s d a c i j m r x n : Nat} {S : Strip} {v book T : V}
  {g : Curve} {b : Budget} {w : List Nat} {fs gs rs : List Curve}

namespace Planned
variable (h : Planned b H u k S v w g x a c book T fs gs rs n)
include h

theorem one (floor : a ≤ s) (hot : Holds H fs (env w s r)) (p : Code) :
    ∃ z, Best a c (reward (width H) (env w s r) g) z ∧
      Work b p examine (.pair (tab H 0 (env w s r)) (examineCtx H u k S v x a c book T))
        (.num z) (examineCost H u k) := by
  let f := env w s r
  let y := width H-c
  let G := S.right x y
  have hf : Up f := env_up _ _ _
  have hg : Up G := padded_up _ _
  have short : f (width H) ≤ width H :=
    Nat.le_trans (env_le_score ..) (Nat.le_trans (score_length ..) h.size)
  have small : G (width H) ≤ width H := padded_le _ _ _
  have cap := h.ready.capacity
  have hp := h.ready.hp
  have fit : f (width H) + width H + G (width H) ≤ b.cap := by omega
  have endp : 0+width H ≤ width H := by omega
  obtain ⟨U,old,charged,get⟩ := h.access h.ready f hot hf short
  have ok := (accelerate h.group old charged (Nat.le_refl _) endp).1
  have run := get p _ (.enter _)
  have J := judges hp hf hg fit (Nat.le_refl _) endp
  have view : Displays b H (scalesFor H H 0 f G) G := ⟨rfl,hp⟩
  have info := brief h.stored h.jump (by omega) view h.parts h.length
  have call := ok x y (dossier H u (scalesFor H H 0 f G) book T) h.row (Nat.sub_le ..) J info p
  let i := leader (S.field (width H) f) 0 (0+width H) x y
  have best : Wins (priority (width H) f G) 0 (width H) i := by
    have a : Wins (priority (width H) f G) 0 (0+width H) i :=
      victor_ok _ (by have := width_pos H; omega)
    rwa [Nat.zero_add] at a
  have full := decode_best floor (Nat.le_of_lt h.segment) h.top best
  rw [←h.rhs] at full
  have eq : G 0 = 0 := padded_low _ (Nat.zero_le _)
  have z : f 0 = 0 := env_zero _ _ _
  have weight := weight_work hp hf hg fit (Nat.le_refl _) endp best.mem.1
    (by have := best.mem.2; omega) p
  rw [z,eq,Nat.add_zero,Nat.sub_zero] at weight
  have e := Work.same b p (.pair (tab H 0 (env w s r)) (examineCtx H u k S v x a c book T))
  have N := e.R.L.L.L
  have span := N.fork Work.zero
  have data := span.fork (e.L.fork (N.fork e.R.R.R.R.L))
  have build := ((span.fork e.L).fork e.R.L.R).use run
  have all := data.fork (e.R.L.L.fork e.R.R.R.R.R)
  have pos := (build.L.fork (e.R.R.R.L.fork all)).use call
  have scoreAt := (data.fork pos).seq weight
  have base := (e.R.R.R.R.L.fork ((N.minus e.R.R.L.L).fork N)).use
    (read_work hp hg (by rw [Nat.zero_add]; omega : G (0+width H) ≤ b.cap) (Nat.sub_le (width H) a) p)
  rw [Nat.zero_add,eq,Nat.sub_zero] at base
  have yval := N.minus e.R.R.L.R
  have delta := N.plus yval (by omega)
  exact ⟨_,full,((base.subtract yval).best (scoreAt.subtract delta)).weaken
    (by unfold examineCost; omega)⟩

end Planned
end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def processGroupsBody : Code :=
  let run := (arg.L.fork arg.R.R.R.R).seq examine
  cursorStep.seq (.test moreGroups ((arg.R.seq .again).larger run) run)

def processGroups := Code.fn processGroupsBody
def processSteps (H u k d : Nat) := levelCount d u * (examineCost H u k + 1)

variable {H k u a c x n : Nat} {S : Strip} {v book T : V}
  {g : Curve} {b : Budget} {w : List Nat} {fs gs rs : List Curve}

theorem Planned.groups {s d : Nat} (h : Planned b H u k S v w g x a c book T fs gs rs n)
    (lo : s ≤ a) (hi : a < s+width d) (top : s+width d ≤ width H)
    (hot : Offered b H u fs w s d) (p : Code) :
    ∃ z, Best a c (reward (width H) (env w a (s+width d)) g) z ∧
      Work b p processGroups (groupPath H u w s d a (examineCtx H u k S v x a c book T))
        (.num z) (processSteps H u k d) := by
  have cap := h.ready.capacity
  have one : 1 ≤ b.cap := by have := h.ready.hp; omega
  let ctx := examineCtx H u k S v x a c book T
  obtain ⟨i,go⟩ := advance one (by omega) lo hi hot ctx
  let cur := groupPath H u w (s+i) (d-u) a ctx
  have test := go.test one processGroupsBody
  have known := go.known
  have z := go.call processGroupsBody
  rcases Nat.lt_or_ge u d with more|stop
  · obtain ⟨q,best,run⟩ := Planned.groups (d := d-u) h go.lo go.hi
      (Nat.le_trans go.top top) go.child processGroupsBody
    have e := go.next more
    rw [e] at known z test
    have v := Work.same b processGroupsBody (V.pair (tab H 0 (env w (s+i+width (d-u)) (s+width d))) cur)
    have low : a ≤ s+i+width (d-u) := Nat.le_of_lt go.hi
    obtain ⟨j,other,w⟩ := h.one low known processGroupsBody
    have ans := (v.L.fork v.R.R.R.R).use w
    have k' := count_fewer h.jump more
    refine ⟨_,best.unionEnv other low go.top,?_⟩
    exact (Work.enter (z.use (test.onWire more ((v.R.use run.again).best ans)))).weaken
      (by unfold processSteps; rw [←k',Nat.succ_mul (levelCount (d-u) u)]; omega)
  · have e := go.last stop
    rw [e] at known z test
    have v := Work.same b processGroupsBody (V.pair (tab H 0 (env w a (s+width d))) cur)
    obtain ⟨j,best,w⟩ := h.one (Nat.le_refl _) known processGroupsBody
    have small : 1 ≤ levelCount d u := Nat.succ_pos _
    have cost := Nat.mul_le_mul_right (examineCost H u k+1) small
    refine ⟨_,best,?_⟩
    exact (Work.enter (z.use (test.offWire (Nat.not_lt.mpr stop)
      ((v.L.fork v.R.R.R.R).use w)))).weaken (by unfold processSteps; omega)
termination_by d
decreasing_by have := h.jump; omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Query one cut. The saved value contains the arity and the right
lookup table. The query builds one stack, then passes it to every
left lookup. -/

structure Stored (b : Budget) (H : Nat) (k : Gear) (A : List Nat) (F : V) (L X R : Nat)
    (book : V) (U W : Pool) (fs gs rs : List Curve) : Prop where
  left : SideReady b H k.span A (view H 0 F) L X U fs
  right : SideReady b H k.span (reflect (width H) A) (view H A.length F) (A.length-R) (A.length-X) W rs
  ready : Supplied b H (fromRight H A X R) (view H A.length F)
  access : Installed b H k.span k.inner (fromRight H A X R) (view H A.length F) fs gs
  search : Searchable b H k.span gs rs book

def savedCut (u : Nat) (book : V) := V.pair (.num (width u)) book

def request (H : Nat) (k : Gear) (A : List Nat) (F : V) (L X R l r a c : Nat) (book : V) :=
  V.pair (savedCut k.span book) (.pair (cutData H k A F L X R) (bounds l r a c))

def trunkCode (w sh : Code) := (w.fork sh.R.R).fork (sh.R.L.fork sh.L)

def rightPath : Code :=
  let strip := arg.R.L.L.R.R.R
  let sh := strip.L.L
  let n := strip.L.R.R.L
  let y := sh.R.L.minus arg.R.R.R.R
  let zero := (sh.L.seq (.fn unitBody)).fork (lit 0)
  let groups := (strip.L.fork ((n.minus arg.R.R.L.R).fork strip.R.R)).seq windowCode
  let ctx := y.fork (zero)
  let keys := trunkCode arg.L.L sh
  groups.fork ((y.fork sh.R.L).fork (keys.fork ctx))

def finishRight : Code :=
  let sh := arg.R.R.L.L.R.R.R.L.L
  let y := sh.R.L.minus arg.R.R.R.R.R
  ((arg.L.L.fork (sh.L.fork y)).seq extendFloorCode).fork arg.L.R

def rightStack := (rightPath.seq profile).keep finishRight
def stackCost (H u : Nat) := H+1+profileSteps H u H+(2*(H+1)+0)

variable {k : Gear} {H l r a c L X R : Nat} {F book T : V} {b : Budget} {A : List Nat}
  {fs gs rs : List Curve} {U W : Pool}

theorem stackRun (src : Source b.cap H k A F) (data : Stored b H k A F L X R book U W fs gs rs)
    (hi : r ≤ R) (xr : X ≤ r) (endp : R ≤ A.length) (ac : a < c) (top : c ≤ width H) (p : Code) :
    let S := fromRight H A X R
    let G := S.right (r-X) (width H-c)
    ∃ T n, n ≤ levelCount H k.span ∧ Patches H rs G T n ∧
      Work b p rightStack (request H k A F L X R l r a c book) (packedRight H G T) (stackCost H k.span) := by
  let S := fromRight H A X R
  let y := width H-c
  let B := reflect (width H) A
  let w := part B (A.length-r) (A.length-X)
  have cap : width H ≤ b.cap := by have := src.capacity; omega
  have hp : 2 ≤ b.cap := by have := data.ready.hp; omega
  have len := Nat.le_trans (part_sub B (A.length-r) (A.length-X)).length_le
    (by simpa [B] using src.order : B.length ≤ width H)
  have hi' := Nat.sub_le_sub_left hi A.length
  have xr' := Nat.sub_le_sub_left xr A.length
  have hist := (data.right.hist _ hi' xr').2
  have offered := data.right.all _ hi' xr'
  obtain ⟨T,n,sz,parts,run⟩ := profileRun hp cap (Nat.le_trans len cap)
    src.jump (a := y) (Nat.zero_le y) (by unfold y; omega) (by omega) offered p
  have join : env w y (0+width H) = score w y := by
    rw [Nat.zero_add]
    exact funext (env_score (fun i h => (src.valid.reflect.part _ _ i h).2) y)
  have eq : S.row (r-X) = w := by
    change part _ (max (A.length-R) (A.length-X-(r-X))) _ = _
    rw [show max (A.length-R) (A.length-X-(r-X)) = A.length-r by omega]
    rfl
  rw [join] at parts
  rw [rightResult,join] at run
  refine ⟨T,n,sz,?_,?_⟩
  · change Patches H rs (withFloor y (score (S.row (r-X)) y)) T n
    rwa [eq]
  let x := request H k A F L X R l r a c book
  have e := Work.same b p x
  have strip := e.R.L.L.R.R.R
  have sh := strip.L.L
  have y' := sh.R.L.minus e.R.R.R.R
  have unit := sh.L.use (unit_work cap 0 p)
  have groups := (strip.L.fork ((strip.L.R.R.L.minus e.R.R.L.R).fork strip.R.R)).use hist.reframe
  have keys := (e.L.L.fork sh.R.R).fork (sh.R.L.fork sh.L)
  have ctx := y'.fork (unit.fork Work.zero)
  have z := y'.out (congrArg V.num (show width H-c=y-0 by simp [y]))
  have get := groups.fork ((z.fork sh.R.L).fork (keys.fork ctx))
  have f := Work.same b p (V.pair (packedRight H (score w y) T) x)
  have sh' := f.R.R.L.L.R.R.R.L.L
  have ext := (f.L.L.fork (sh'.L.fork (sh'.R.L.minus f.R.R.R.R.R))).use
    (build_padded w (Nat.sub_le _ _) cap p)
  change Work b p rightStack x (packedRight H (padded (S.row (r-X)) y) T) _
  rw [eq]
  exact ((get.seq run).keep (ext.fork f.L.R)).weaken (by unfold stackCost; omega)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def leftPath : Code :=
  let data := arg.R.R.L
  let rect := arg.R.R.R
  let left := data.R
  let sh := left.L.L
  let X := left.R.R
  let a := rect.R.L
  let groups := (left.L.fork (rect.L.L.fork X)).seq windowCode
  let key := (sh.R.L.fork arg.R.L.L).fork data.L.R.R
  let stack := arg.L.L.fork (arg.R.L.R.fork arg.L.R)
  let ctx := key.fork (rect.R.fork ((rect.L.R.minus X).fork stack))
  groups.fork ((a.fork sh.R.L).fork ((trunkCode arg.R.L.L sh).fork ctx))

def bothSides := rightStack.keep (leftPath.seq processGroups)
def bothSteps (H : Nat) (k : Gear) := stackCost H k.span + processSteps H k.span k.inner H

variable {k : Gear} {H l r a c L X R : Nat} {F book : V} {b : Budget} {A : List Nat}
  {fs gs rs : List Curve} {U W : Pool}

theorem askSides (src : Source b.cap H k A F) (data : Stored b H k A F L X R book U W fs gs rs)
    (lo : L ≤ l) (lx : l < X) (xr : X ≤ r) (hi : r ≤ R) (endp : R ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    Work b p bothSides (request H k A F L X R l r a c book)
      (.num (box A l r a c)) (bothSteps H k) := by
  let S := fromRight H A X R
  let v := view H A.length F
  let f := score (part A l X) a
  let g := score (part (reflect (width H) A) (A.length-r) (A.length-X)) (width H-c)
  have size := src.order
  obtain ⟨T,n,sz,parts,get⟩ := stackRun (l := l) src data hi xr endp ac top p
  have first := (data.left.hist _ lo (Nat.le_of_lt lx)).2
  have held := data.left.all _ lo (Nat.le_of_lt lx)
  have eq : S.row (r-X) = part (reflect (width H) A) (A.length-r) (A.length-X) := by
    change part _ (max (A.length-R) (A.length-X-(r-X))) _ = _
    rw [show max (A.length-R) (A.length-X-(r-X)) = A.length-r by omega]
    rfl
  have groups : Planned b H k.span k.inner S v (part A l X) g (r-X) a c book T fs gs rs n :=
    ⟨data.ready,src.groups,src.jump,Nat.le_trans (part_sub ..).length_le size,
      by omega,by rw [eq],ac,top,data.search,parts,sz,data.access⟩
  obtain ⟨z,best,run⟩ := groups.groups (Nat.zero_le a) (by omega) (by omega) held p
  have joined : env (part A l X) a (width H) = f :=
    funext (env_score (fun i h => (src.valid.part l X i h).2) a)
  rw [Nat.zero_add,joined] at best
  have peak : Peak f g H 0 0 a c z := by
    have f0 : f 0 = 0 := cap_zero _ (Nat.zero_le _)
    have g0 : g 0 = 0 := cap_zero _ (Nat.zero_le _)
    unfold reward at best
    simpa only [Peak,Nat.zero_add,f0,g0,Nat.add_zero] using best
  have output := (peak.toSide rfl src.valid xr (by omega) (Nat.le_refl _) top).full
    (Nat.le_of_lt lx) xr (Nat.le_of_lt ac)
  rw [output] at run
  have e := Work.same b p (V.pair (packedRight H (S.right (r-X) (width H-c)) T)
    (request H k A F L X R l r a c book))
  have data := e.R.R.L
  have rect := e.R.R.R
  have left := data.R
  have sh := left.L.L
  have a' := rect.R.L.out (congrArg V.num (Nat.sub_zero a).symm)
  have idx := (left.L.fork (rect.L.L.fork left.R.R)).use first.reframe
  have key := (sh.R.L.fork e.R.L.L).fork data.L.R.R
  have stack := e.L.L.fork (e.R.L.R.fork e.L.R)
  have ctx := key.fork (rect.R.fork ((rect.L.R.minus left.R.R).fork stack))
  have keys := (e.R.L.L.fork sh.R.R).fork (sh.R.L.fork sh.L)
  have prep := idx.fork ((a'.fork sh.R.L).fork (keys.fork ctx))
  exact get.keep (prep.use run)

end RangeLIS.Fast

namespace RangeLIS.Fast

/-! A common digit bound for all lists. Ranks are stored in radix
2^H, even when a complete list is much longer than 2^H. No list
length or cost bound below is a scalar parameter to the program. -/

def leftLimit (H u D : Nat) :=
  groupCount H u D + (bandPool H u D + histCost H D)*2

def stampLimit (H u k D : Nat) := witnessCount H k (leftLimit H u D)

def rightLimit (H u k D : Nat) :=
  let g := stampLimit H u k D
  let n := leftLimit H u D
  (g+n+1) + (savedNames H g n + 2)*width u

def Digits (H d n : Nat) := n ≤ width H ^ d

variable {H d e u k x y D : Nat}

theorem Digits.more (a : Digits H d x) (le : d ≤ e) : Digits H e x :=
  Nat.le_trans a (Nat.pow_le_pow_right (width_pos H) le)

theorem Digits.prod (a : Digits H d x) (b : Digits H e y) : Digits H (d+e) (x*y) := by
  rw [Digits,Nat.pow_add]
  exact Nat.mul_le_mul a b

theorem Digits.sum (hp : 0 < H) (a : Digits H d x) (b : Digits H e y) : Digits H (max d e+1) (x+y) := by
  have lim : 2 ≤ width H := width_mono (show 1 ≤ H from hp)
  rw [Digits,Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ lim)
  rw [Nat.mul_two]
  exact Nat.add_le_add (a.more (Nat.le_max_left ..)) (b.more (Nat.le_max_right ..))

theorem Digits.unit (le : x ≤ width H) : Digits H 1 x := by rwa [Digits,Nat.pow_one]

theorem Digits.asWidth (a : Digits H d x) : x ≤ width (H*d) := by
  unfold Digits width at *
  rwa [Nat.pow_mul]

theorem digitsWidth (hp : 0 < H) (le : k ≤ H+1) : Digits H 2 (width k) := by
  rw [Digits,width,width,←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem leftDigits (hp : 0 < H) (span : u ≤ H+1) (size : D ≤ width H) :
    Digits H 12 (leftLimit H u D) := by
  have w : H+1 ≤ width H := Nat.lt_two_pow_self
  have h := Digits.unit w
  have one := Digits.unit (width_pos H)
  have two := Digits.unit (by omega : 2 ≤ width H)
  have h2 := h.sum hp one
  have small := (Digits.unit size).sum hp one
  have search : Digits H 3 (searchCost H H) := h2.prod h
  have unit : Digits H 7 (histUnit H) :=
    ((((search.sum hp h).sum hp search).sum hp h).sum hp one)
  have sizeG : Digits H 5 (groupCount H u D) := (small.prod h).prod (digitsWidth hp span)
  have take : Digits H 4 (takeSteps H u) :=
    ((Digits.unit (H := H) (show u ≤ width H by omega)).sum hp one).prod h2
  exact sizeG.sum hp (((sizeG.prod take).sum hp (small.prod unit)).prod two)

theorem rightDigits (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1)
    (size : D ≤ width H) : Digits H 24 (rightLimit H u k D) := by
  have w : H+1 ≤ width H := Nat.lt_two_pow_self
  have h := Digits.unit w
  have l := Digits.unit (by omega : H ≤ width H)
  have one := Digits.unit (width_pos H)
  have two := Digits.unit (by omega : 2 ≤ width H)
  have n := leftDigits hp span size
  have g : Digits H 15 (stampLimit H u k D) := (l.prod n).prod (digitsWidth hp group)
  have stamp : Digits H 4 (stampNames H) := l.sum hp ((h.sum hp one).prod h)
  exact ((g.sum hp n).sum hp one).sum hp
    ((((g.prod stamp).sum hp n).sum hp two).prod (digitsWidth hp span))

variable {b : Budget} {U : List V}

theorem limits (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1) (size : D ≤ width H)
    (dc : rankDigits ≤ b.cap) (cap : width H+1 ≤ b.cap) (pos : 0 < u)
    (sz : U.length ≤ savedNames H (stampLimit H u k D) (leftLimit H u D)) :
    Roster b H u (width H) (width H) (rightLimit H u k D) rankDigits (sortHeight H) U := by
  have m := (rightDigits hp span group size).more (show 24 ≤ rankDigits by decide)
  refine ⟨by have := width_pos H; omega,cap,by omega,m.asWidth,m,width_pos _,by omega,dc,pos,?_⟩
  unfold rightLimit
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 2)) (Nat.le_add_left ..)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! A cut construction first gathers all first-letter bands on both
sides. Stamps collected on the left are included in the right catalog. -/

def makeTicket : Code :=
  let settings := arg.R.L
  (settings.R.L.fork arg.L).fork settings.R.R

def bandCfg := arg.L.fork arg.R.R.L.L.R.R
def leftBands := (bandCfg.fork arg.R.R).seq windowBands
def rightBands := (bandCfg.fork arg.R.L.R.R.R).seq windowBands
def prepareGuides := (makeTicket.fork leftBands).seq makeGuides
def buildCatalog : Code :=
  let sh := arg.R.R.L.L
  let cfg := (arg.R.L.L.fork arg.L).fork (sh.L.fork sh.R.L)
  (cfg.fork (prepareGuides.fork rightBands)).seq rightCode

def catalogCost (H : Nat) (k : Gear) (D : Nat) :=
  let u := k.span
  let m := k.inner
  (windowSteps H u D + guideTime H u m (leftLimit H u D) (sortHeight H) + windowSteps H u D) +
    rightTime H u (rightLimit H u m D) (stampLimit H u m D)

variable {k : Gear} {H D L X R : Nat} {F book : V} {b : Budget} {A : List Nat}
  {U W : Pool}

theorem catalogRun (src : Source b.cap H k A F) (hp : 0 < H) (sp : k.span ≤ H+1)
    (dc : rankDigits ≤ b.cap) (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D) (dim : D ≤ width H)
    (left : History b H A (view H 0 F) L X U)
    (right : History b H (reflect (width H) A) (view H A.length F) (A.length-R) (A.length-X) W)
    (lc : U.length ≤ histCost H D) (rc : W.length ≤ histCost H D) (p : Code) :
    let x := V.pair (.num (width k.span)) (cutData H k A F L X R)
    ∃ book, Work b p buildCatalog x book (catalogCost H k D) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p buildCatalog x →
        ∃ fs gs rs, Stored c H k A F L X R book U W fs gs rs := by
  let S := fromRight H A X R
  let v := view H A.length F
  let u := k.span
  let x := V.pair (.num (width u)) (cutData H k A F L X R)
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  have small : (reflect (width H) A).length ≤ width H := by simpa using src.order
  have le : A.length-R ≤ A.length-X := Nat.sub_le_sub_left xr _
  have sup : Supplied b H S v := ⟨src.capacity,le,small,src.valid.reflect,W,right⟩
  obtain ⟨fs,f,l,lh⟩ := windowRun cap src.array.forward src.order
    (Nat.le_trans xr rr) lx ls left u p
  obtain ⟨ts,t,r,rh⟩ := windowRun cap src.array.backward small (by simp) le
    (show A.length-X-(A.length-R) ≤ D by omega) right u p
  obtain ⟨I,si,lf⟩ := f.pool
  obtain ⟨J,sj,rt⟩ := t.pool
  have lg := (leftDigits hp sp dim).more (show 12 ≤ rankDigits by decide)
  have tail : groupCount H u D ≤ leftLimit H u D := Nat.le_add_right ..
  have leftSize := Nat.le_trans f.size tail
  have pool : (I++U).length*2 ≤ leftLimit H u D := by
    rw [List.length_append,leftLimit]
    omega
  obtain ⟨gs,sg,valid,guide,store⟩ := guidesRun sup src.groups src.jump f.valid lf leftSize
    lg.asWidth pool p
  obtain ⟨V',sz,kept⟩ := allKept sup right valid (fun a m => (t.valid a m).1) rt
  have bc : V'.length ≤ savedNames H (stampLimit H u k.inner D) (leftLimit H u D) := by
    apply Nat.le_trans sz
    exact Nat.add_le_add (Nat.mul_le_mul_right _ sg) (by unfold leftLimit; omega)
  have n : (rightWords gs ts).length ≤ rightLimit H u k.inner D := by
    have capG : gs.length ≤ stampLimit H u k.inner D := sg
    have capR := Nat.le_trans t.size tail
    rw [rightWords,List.length_cons,List.length_append]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add capG capR)) (Nat.le_add_right ..)
  have budget := limits hp sp src.groups.bound dim dc cap src.jump bc
  obtain ⟨T,finish,used⟩ := catalogRight budget (correctRight valid t.valid) kept n sg p
  have e := Work.same b p x
  have sh := e.R.R.L.L
  have bands := e.L.fork sh.R.R
  have settings := e.R.L
  have key := (settings.R.L.fork e.L).fork settings.R.R
  have lf := (bands.fork e.R.R).use l
  have rt := (bands.fork settings.R.R.R).use r
  have g := (key.fork lf).seq guide
  have cfg := (settings.L.fork e.L).fork (sh.L.fork sh.R.L)
  have init := cfg.fork (g.fork rt)
  refine ⟨T,(init.seq finish).weaken (by simp only [catalogCost,u,sortHeight,stampLimit,Nat.zero_add]; exact Nat.le_refl _),?_⟩
  intro c eq hot
  have m := hot.before.fork.2.fork
  have left' := lh c eq (recover m.1.before.fork.2 (bands.fork e.R.R) eq)
  have right' := rh c eq (recover m.2 (bands.fork settings.R.R.R) eq)
  have access := store c eq (recover m.1 (key.fork lf) eq)
  have search := used c eq (recover hot init eq)
  have sup' : Supplied c H S v :=
    ⟨eq.symm ▸ src.capacity,le,small,src.valid.reflect,W,right'.hist⟩
  exact ⟨_,_,_,left',right',sup',access,search⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Pay the common histories once, and cache the result of the
whole catalog construction for subsequent cut lookups. -/

def arityBody : Code :=
  let rest := (arg.minus (lit 1)).seq .again
  .test arg (rest.keep (arg.L.plus arg.L)) (lit 1)

def scaleCut := (arg.L.L.seq (.fn arityBody)).fork arg
def primeBody := scaleCut.seq (arg.L.fork buildCatalog)
def fastPrime := Code.fn primeBody

def cutCost (H : Nat) (k : Gear) (D : Nat) :=
  histCost H D + histCost H D + (k.span+1+catalogCost H k D+1)

structure Sized (cap H : Nat) (k : Gear) (A : List Nat) (F : V) : Prop extends Source cap H k A F where
  height : 0 < H
  span : k.span ≤ H+1
  digits : rankDigits ≤ cap

def CachedCut (b : Budget) (H : Nat) (k : Gear) (A : List Nat) (F : V) (L X R : Nat) :=
  ∃ book U W fs gs rs, Stored b H k A F L X R book U W fs gs rs ∧
    ∀ p, Wire b p fastPrime (cutData H k A F L X R) (savedCut k.span book)

variable {k : Gear} {H D L X R u : Nat} {F : V} {b : Budget} {A : List Nat}

theorem arityRun (cap : width u ≤ b.cap) (p : Code) :
    Work b p (.fn arityBody) (.num u) (.num (width u)) (u+1) := by
  have one := Nat.le_trans (width_pos _) cap
  induction u with
  | zero =>
    have e := Work.same b arityBody (.num 0)
    exact Work.enter (e.iszero (Work.lit one))
  | succ u ih =>
    rw [width_next] at cap
    have e := Work.same b arityBody (.num (u+1))
    have r := (e.minus (Work.lit one)).use (ih (by omega)).again
    have z := Work.same b arityBody (V.pair (.num (width u)) (.num (u+1)))
    have more := (z.L.plus z.L cap).out (congrArg V.num (width_next u).symm)
    exact Work.enter (e.nz (Nat.succ_ne_zero _) (r.keep more))

theorem Sized.prep (src : Sized b.cap H k A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D) (dim : D ≤ width H) (p : Code) :
    let x := cutData H k A F L X R
    ∃ v, Work b p fastPrime x v (cutCost H k D) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p fastPrime x → CachedCut c H k A F L X R := by
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  obtain ⟨I,U,ic,uc,left⟩ := history cap src.array.forward src.valid src.order lx
    (Nat.le_trans xr rr)
  obtain ⟨J,W,jc,wc,right⟩ := history cap src.array.backward src.valid.reflect
    (by simpa using src.order) (show A.length-R ≤ A.length-X by omega) (by simp)
  let a : Budget := ⟨b.cap,(I++J)++b.shared⟩
  have lsub : I ⊆ a.shared := List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left ..)
  have rsub : J ⊆ a.shared := List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left ..)
  have i := histCost.mono H ls
  have j := histCost.mono H (show A.length-X-(A.length-R) ≤ D by omega)
  obtain ⟨book,call,post⟩ := catalogRun (b := a) src.toSource src.height src.span src.digits lx xr rr ls rs dim
    (left.more rfl lsub) (right.more rfl rsub) (Nat.le_trans uc i) (Nat.le_trans wc j) primeBody
  let x := cutData H k A F L X R
  have e := Work.same a primeBody x
  have u : width k.span ≤ a.cap := by
    apply Nat.le_trans (width_mono src.span)
    change width (H+1) ≤ b.cap
    rw [width_next]
    have := src.capacity
    omega
  have seed := (e.L.L.use (arityRun u primeBody)).fork e
  have f := Work.same a primeBody (.pair (.num (width k.span)) x)
  have run := Work.enter (f := p) (seed.seq (f.L.fork call))
  have cold := Work.pay (b := b) (I++J) run
  refine ⟨_,cold.weaken (by rw [List.length_append,cutCost]; omega),?_⟩
  intro c eq hot
  obtain ⟨fs,gs,rs,h⟩ := post c eq (recover hot.body seed eq).fork.2
  exact ⟨_,_,_,_,_,_,h,fun _ => (hot.result cold eq).reframe⟩

def queryCut := (arg.L.seq fastPrime).keep bothSides

theorem queryReady {l r a c : Nat} (src : Source b.cap H k A F) (hot : CachedCut b H k A F L X R)
    (lo : L ≤ l) (lx : l < X) (xr : X ≤ r) (hi : r ≤ R) (endp : R ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    Work b p queryCut (.pair (cutData H k A F L X R) (bounds l r a c))
      (.num (box A l r a c)) (bothSteps H k) := by
  obtain ⟨book,U,W,fs,gs,rs,data,read⟩ := hot
  have e := Work.same b p (.pair (cutData H k A F L X R) (bounds l r a c))
  exact ((e.L.use (read p)).keep (askSides src data lo lx xr hi endp ac top p)).weaken (by omega)

end RangeLIS.Fast

namespace RangeLIS.Fast

/-! The charge for a cut of padded length D is at most D+1 times
the charge for length zero. This includes all sorts, all rank
tables and the work of enumerating their inputs. -/

def Scales (D x y : Nat) := x ≤ (D+1)*y

namespace Scales

variable {D x y z w : Nat}

theorem fixed {x : Nat} : Scales D x x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem start : Scales D (D+1) (0+1) := by simp [Scales]

theorem add (a : Scales D x y) (b : Scales D z w) : Scales D (x+z) (y+w) := by
  rw [Scales,Nat.mul_add]
  exact Nat.add_le_add a b

theorem right (a : Scales D x y) (z : Nat) : Scales D (x*z) (y*z) := by
  rw [Scales,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ a

theorem left (a : Scales D x y) (z : Nat) : Scales D (z*x) (z*y) := by
  rw [Nat.mul_comm z x,Nat.mul_comm z y]
  exact a.right z

theorem succ (a : Scales D x y) : Scales D (x+1) (y+1) := a.add fixed

theorem gather (a : Scales D x y) (j k : Nat) :
    Scales D (gatherCost x j k) (gatherCost y j k) := (a.right _).succ

theorem sort (a : Scales D x y) (j t : Nat) :
    Scales D (sortSteps j x t) (sortSteps j y t) := ((a.right _).right _).succ

theorem rank (a : Scales D x y) (j d h : Nat) :
    Scales D (rankSteps x j d h) (rankSteps y j d h) :=
  (((a.sort j h).add (fixed.add (a.right _))).add (a.right _).succ).succ

theorem square (a : Scales D x y) (w : Nat) :
    Scales D (squareSteps w x) (squareSteps w y) :=
  (((a.succ.left w).succ.succ).left w).succ

theorem books (a : Scales D x y) (h u d t i : Nat) :
    Scales D (bookSteps h u x d t i) (bookSteps h u y d t i) :=
  (((((a.rank _ d t).square _).add (a.sort _ t)).add (a.gather _ _)).succ).left _

theorem find (a : Scales D x y) (H t : Nat) :
    Scales D (findCost H t x) (findCost H t y) :=
  (a.gather ..).add (((((a.sort _ t).add (a.gather ..)).add a.succ).succ).left _)

theorem guides (a : Scales D x y) (H u k t : Nat) :
    Scales D (guideTime H u k x t) (guideTime H u k y t) :=
  (a.right _).add ((fixed.add (a.find H t)).add ((a.left H).gather ..))

theorem group (H u : Nat) : Scales D (groupCount H u D) (groupCount H u 0) :=
  (start.right _).right _

theorem window (H u : Nat) : Scales D (windowSteps H u D) (windowSteps H u 0) :=
  (start.right _).add ((start.right _).gather ..)

theorem band (H u : Nat) : Scales D (leftLimit H u D) (leftLimit H u 0) :=
  (group H u).add ((((group H u).right _).add (start.right _)).right 2)

theorem stamp (H u k : Nat) : Scales D (stampLimit H u k D) (stampLimit H u k 0) :=
  ((band H u).left H).right _

theorem names (H u k : Nat) : Scales D (rightLimit H u k D) (rightLimit H u k 0) :=
  let g := stamp (D := D) H u k
  let n := band (D := D) H u
  (g.add n).succ.add ((((g.right _).add n).add fixed).right _)

theorem catalog (H : Nat) (k : Gear) :
    Scales D (catalogCost H k D) (catalogCost H k 0) :=
  let u := k.span
  let m := k.inner
  let w := window (D := D) H u
  ((w.add ((band H u).guides H u m _)).add w).add
    ((fixed.add (stamp H u m).succ).add ((names H u m).books ..))

theorem cut (H : Nat) (k : Gear) : Scales D (cutCost H k D) (cutCost H k 0) :=
  ((start.right _).add (start.right _)).add (fixed.add (catalog H k)).succ

end Scales

def unitCost (H : Nat) (k : Gear) := 2*cutCost H k 0 + 1
def treeCost (H : Nat) (k : Gear) (h : Nat) := (h+1)*(width h*unitCost H k)

theorem oneLevel (H : Nat) (k : Gear) (h : Nat) :
    cutCost H k (width h)+1 ≤ width h * unitCost H k := by
  have w := width_pos h
  have d : cutCost H k (width h) ≤ (width h+1)*cutCost H k 0 := Scales.cut H k
  have m := Nat.mul_le_mul_right (cutCost H k 0) (show width h+1 ≤ width h*2 by omega)
  rw [unitCost,Nat.mul_add,←Nat.mul_assoc,Nat.mul_one]
  omega

theorem nextLevel (H : Nat) (k : Gear) (h : Nat) :
    cutCost H k (width (h+1)) + (treeCost H k h + treeCost H k h) + 1 ≤ treeCost H k (h+1) := by
  have := oneLevel H k (h+1)
  have eq : width (h+1)*unitCost H k = width h*unitCost H k + width h*unitCost H k := by
    rw [width_next,Nat.add_mul]
  unfold treeCost
  rw [Nat.succ_mul (h+1),eq,Nat.mul_add]
  omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def startTreeBody : Code :=
  let next := ((divideLeft arg).seq .again).fork ((divideRight arg).seq .again)
  let branch := Code.test (arg.R.R.quot (lit 2)) next (lit 0)
  ((prepareSide.seq fastPrime).fork branch).seq (lit 0)

def startTree := Code.fn startTreeBody

variable {b : Budget} {k : Gear} {H s h : Nat} {A : List Nat} {F : V} {p : Code}

theorem Sized.here (src : Sized b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    let x := divideArgs H k A.length F s h
    ∃ v, Work b p (prepareSide.seq fastPrime) x v (cutCost H k (width h)) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p (prepareSide.seq fastPrime) x →
        CachedCut c H k A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length) := by
  have both := center_bound s h
  have w := side_work (b := b) src.toSource top p
  have lx : min s A.length ≤ pivot A.length s h := by unfold pivot; omega
  have xr : pivot A.length s h ≤ min (s+width h) A.length := by unfold pivot; omega
  obtain ⟨v,run,h⟩ := src.prep (b := b) (D := width h) lx xr (by omega)
    (by unfold pivot; omega) (by unfold pivot; omega) (by omega) p
  exact ⟨_,w.use run,fun c e hot => h c e (recover hot w e)⟩

theorem startRun (src : Sized b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    Work b p startTree (divideArgs H k A.length F s h) (.num 0) (treeCost H k h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b startTreeBody (divideArgs H k A.length F s 0)
    have z : Wire b startTreeBody (arg.R.R.quot (lit 2)) (divideArgs H k A.length F s 0)
        (.num 0) := w.R.R.quot (Work.lit two)
    obtain ⟨v,f,_⟩ := src.here (b := b) top startTreeBody
    refine Work.weaken (Work.enter ((f.fork (z.iszero Work.zero)).seq Work.zero)) ?_
    rw [treeCost,Nat.one_mul]
    exact oneLevel ..
  | succ h ih =>
    have w := Work.same b startTreeBody (divideArgs H k A.length F s (h+1))
    obtain ⟨l,r⟩ := w.subtrees two (Nat.le_trans top (src.room (b := b)))
    have wh := width_next h
    have left := l.use (ih (by omega)).again
    have right := r.use (ih (by omega)).again
    have pos := Nat.ne_of_gt (width_pos h)
    obtain ⟨v,f,_⟩ := src.here (b := b) top startTreeBody
    refine Work.weaken (Work.enter ?_) (nextLevel ..)
    exact (f.fork ((w.half two).nz pos (left.fork right))).seq Work.zero

theorem preparedHere (src : Sized b.cap H k A F) (top : s+width h ≤ width H)
    (run : Cached b p startTree (divideArgs H k A.length F s h)) :
    CachedCut b H k A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length) := by
  obtain ⟨_,_,h⟩ := src.here (b := b) top startTreeBody
  exact h b rfl run.body.before.fork.1

theorem preparedBelow (src : Sized b.cap H k A F) (top : s+width (h+1) ≤ width H)
    (run : Cached b p startTree (divideArgs H k A.length F s (h+1))) :
    Cached b arg startTree (divideArgs H k A.length F s h) ∧
    Cached b arg startTree (divideArgs H k A.length F (s+width h) h) := by
  have two := src.two (b := b)
  have w := Work.same b startTreeBody (divideArgs H k A.length F s (h+1))
  obtain ⟨l,r⟩ := w.subtrees two (Nat.le_trans top (src.room (b := b)))
  have branch := (run.body.before.fork.2.yes (w.half two) (Nat.ne_of_gt (width_pos h))).fork
  exact ⟨(branch.1.after l).unroll,(branch.2.after r).unroll⟩

end RangeLIS.Fast

/-! Locate a cut strictly after the left index floor and no later than
the right endpoint. The singleton case also has this form. -/

namespace RangeLIS.Fast
open Code

def lookupHere := ((arg.L.seq prepareSide).fork arg.R).seq queryCut

def findCutBody : Code :=
  let X := midCode arg.L
  let left := ((divideLeft arg.L).fork arg.R).seq .again
  let right := ((divideRight arg.L).fork arg.R).seq .again
  .test (arg.R.L.L.less X) (.test (arg.R.L.R.less X) left lookupHere) right

def findCut := Code.fn findCutBody
def findSteps (H : Nat) (k : Gear) (h : Nat) := bothSteps H k + (h+1)

variable {b : Budget} {k : Gear} {H s h l r a c : Nat} {A : List Nat} {F : V} {p : Code}

theorem lookupRun (src : Sized b.cap H k A F) (top : s+width h ≤ width H)
    (hot : Cached b arg startTree (divideArgs H k A.length F s h))
    (lo : s ≤ l) (hi : r ≤ s+width h) (rr : r ≤ A.length)
    (lx : l < pivot A.length s h) (xr : pivot A.length s h ≤ r)
    (ac : a < c) (high : c ≤ width H) (p : Code) :
    Work b p lookupHere (.pair (divideArgs H k A.length F s h) (bounds l r a c))
      (.num (box A l r a c)) (bothSteps H k) := by
  have primed := preparedHere src top hot
  have a' := Work.same b p (.pair (divideArgs H k A.length F s h) (bounds l r a c))
  have q := queryReady src.toSource primed (by omega) lx xr (by omega) (by omega) ac high p
  exact ((a'.L.use (side_work src.toSource top p)).fork a'.R).use q

theorem findCutRun (src : Sized b.cap H k A F) (top : s+width h ≤ width H)
    (hot : Cached b arg startTree (divideArgs H k A.length F s h))
    (lo : s ≤ l) (hi : r ≤ s+width h) (lr : l < r) (rr : r ≤ A.length)
    (ac : a < c) (high : c ≤ width H) (p : Code) :
    Work b p findCut (.pair (divideArgs H k A.length F s h) (bounds l r a c))
      (.num (box A l r a c)) (findSteps H k h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b findCutBody (.pair (divideArgs H k A.length F s 0) (bounds l r a c))
    have m := w.left.midCode two (Nat.le_trans top (src.room (b := b)))
    have eq : pivot A.length s 0 = r := by
      unfold pivot center
      rw [width_zero] at hi ⊢
      omega
    have lx : l < pivot A.length s 0 := by omega
    have xr : pivot A.length s 0 ≤ r := by omega
    exact Work.enter (w.R.L.L.lt m lx (w.R.L.R.ge m xr
      (lookupRun src top hot lo hi rr lx xr ac high _)))
  | succ h ih =>
    have w := Work.same b findCutBody (.pair (divideArgs H k A.length F s (h+1)) (bounds l r a c))
    have cap := Nat.le_trans top (src.room (b := b))
    have m := w.left.midCode two cap
    obtain ⟨left,right⟩ := w.left.subtrees two cap
    obtain ⟨u,v⟩ := preparedBelow src top hot
    have eq : pivot A.length s (h+1) = min (s+width h) A.length := by rw [pivot,center_eq]
    have wh := width_next h
    apply Work.enter
    by_cases lt : l < pivot A.length s (h+1)
    · apply w.R.L.L.lt m lt
      by_cases low : r < pivot A.length s (h+1)
      · exact w.R.L.R.lt m low ((left.fork w.R).use (ih (by omega) u lo (by omega)).again)
      · have high' := Nat.le_of_not_lt low
        exact w.R.L.R.ge m high'
          ((lookupRun src top hot lo hi rr lt high' ac high _).weaken (Nat.le_add_right _ _))
    · exact w.R.L.L.ge m (Nat.le_of_not_lt lt)
        ((right.fork w.R).use (ih (by omega) v (by omega) (by omega)).again)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! The faster static pair uses the wide dictionary and the same
choice of group lengths as the wide variant of the first index. -/

def swiftSetup (sched : Schedule) := (accessRoot (.wide sched)).seq startTree

def swiftAsk (sched : Schedule) : Code :=
  let q := arg.R.R.L
  let xs := (q.L.L.minus (lit 1)).fork q.L.R
  let ys := (q.R.L.minus (lit 1)).fork q.R.R
  ((accessRoot (.wide sched)).fork (xs.fork ys)).seq findCut

def setupSteps (H : Nat) (k : Gear) (n : Nat) := bootSteps H n + treeCost H k H
def querySteps (H : Nat) (k : Gear) := findSteps H k H

structure Running (sched : Schedule) (b : Budget) (n H : Nat) (k : Gear) (A : List Nat) (F : V) : Prop where
  length : A.length = n
  source : Sized b.cap H k A F
  boot : Wire b arg (.fn (rootBodyCode (.wide sched))) (rootArgs n A) (divideArgs H k A.length F 0 H)
  warm : Cached b arg startTree (divideArgs H k A.length F 0 H)

variable {sched : Schedule} {b : Budget} {H n : Nat} {k : Gear} {F : V} {A : List Nat} {q : Rect}

theorem Running.ask (h : Running sched b n H k A F) (ok : Legal n q) (p : Code) :
    Work b p (swiftAsk sched) (input n A [q]) (.num (lenFor A q)) (querySteps H k) := by
  obtain ⟨l,lr,r,a,ac,c⟩ := ok
  have := h.length
  have := h.source.order
  have answer := findCutRun h.source (by omega) h.warm (Nat.zero_le (q.l-1))
    (by omega : q.r ≤ 0+width H) (by omega) (by omega)
    (by omega : q.a-1 < q.b) (by omega) p
  have e := Work.same b p (input n A [q])
  have one : 1 ≤ b.cap := by have := h.source.capacity; omega
  have w := e.R.R.L
  have root := (e.L.fork e.R.L).use h.boot.reframe
  have x := (w.L.L.minus (Work.lit one)).fork w.L.R
  have y := (w.R.L.minus (Work.lit one)).fork w.R.R
  exact (root.fork (x.fork y)).use answer

theorem spanOK (sched : Schedule) (hp : 0 < H) : (knob (.wide sched) H).span ≤ H+1 := by
  have b := (knob_valid (.wide sched) hp).bound
  simp only [knob,fanWidth] at b ⊢
  omega

theorem executions (sched : Schedule) (perm : Permutation n A) :
    ∃ k m t, k = knob (.wide sched) (logN n) ∧
      Run (limit n) (swiftSetup sched) (swiftSetup sched) (input n A []) blank (.num 0) m t ∧
      t ≤ (setupSteps (logN n) k n+1)*(swiftSetup sched).nodes ∧
      ∀ q, Legal n q → ∃ r u,
        Run (limit n) (swiftAsk sched) (swiftAsk sched) (input n A [q]) m (.num (lenFor A q)) r u ∧
        u ≤ (querySteps (logN n) k+1)*(swiftAsk sched).nodes := by
  obtain ⟨k,F,t,src,root⟩ := boot_steps (.wide sched) perm (swiftSetup sched)
  have data : Sized (limit n) (logN n) k A F :=
    ⟨src,log_positive n,t.symm ▸ spanOK sched (log_positive n),by unfold limit rankDigits; omega⟩
  have e := Work.same ⟨limit n,[]⟩ (swiftSetup sched) (input n A [])
  have prep := startRun (b := ⟨limit n,[]⟩) data (by omega : 0+width (logN n) ≤ width (logN n)) (swiftSetup sched)
  have setup : Work ⟨limit n,[]⟩ (swiftSetup sched) (swiftSetup sched) (input n A []) (.num 0)
      (setupSteps (logN n) k n) := ((e.L.fork e.R.L).use root).seq prep
  obtain ⟨m,r,run,steps⟩ := setup.cold
  obtain ⟨K,_,full,w⟩ := run.filled (CompleteCache.empty _)
  let b : Budget := ⟨limit n,K⟩
  have fresh := Work.same b (swiftSetup sched) (input n A [])
  have call := (w.cached.before.after (fresh.L.fork fresh.R.L)).result root rfl
  have warm := w.cached.after ((fresh.L.fork fresh.R.L).use call)
  have ready : Running sched b n (logN n) k A F := ⟨perm.size,data,call.reframe,warm.frame _⟩
  exact ⟨k,m,r,t,run,steps,fun q ok => full.run (ready.ask ok (swiftAsk sched))⟩

end RangeLIS.Fast
