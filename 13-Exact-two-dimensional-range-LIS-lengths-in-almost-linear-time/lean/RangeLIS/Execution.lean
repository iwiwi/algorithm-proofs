module

public import RangeLIS.Race

@[expose] public section

/-!
Use the same radix walk to combine groups on either side of a split.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def foldBody (one : Code) : Code :=
  let run := (arg.L.fork arg.R.R.R.R).seq one
  cursorStep.seq (.test moreGroups ((arg.R.seq .again).larger run) run)

def foldBands (one : Code) := Code.fn (foldBody one)
def foldTime (u d k : Nat) := levelCount d u * (k+1)

variable {H u k s d a c m r p q i j N y : Nat} {b : Budget} {ctx : V}
  {fs : List Curve} {w : List Nat} {f g : Curve} {one : Code} {P : Curve → Nat → Prop}

theorem foldRun {s d : Nat} (pos : 0 < u) (unit : 1 ≤ b.cap) (cap : width H ≤ b.cap)
    (lo : s ≤ a) (hi : a < s+width d) (top : s+width d ≤ width H)
    (hot : Offered b H u fs w s d)
    (task : ∀ l r, a ≤ l → Holds H fs (env w l r) → ∀ p,
      ∃ z, P (env w l r) z ∧ Work b p one (.pair (surface H (env w l r)) ctx) (.num z) k)
    (combine : ∀ m r i j, P (env w a m) i → P (env w m r) j → a ≤ m → m ≤ r →
      P (env w a r) (max i j)) (p : Code) :
    ∃ z, P (env w a (s+width d)) z ∧
      Work b p (foldBands one) (groupPath H u w s d a ctx) (.num z) (foldTime u d k) := by
  obtain ⟨i,go⟩ := advance unit (by omega) lo hi hot ctx
  let cur := groupPath H u w (s+i) (d-u) a ctx
  have test := go.test unit (foldBody one)
  have known := go.known
  have z := go.call (foldBody one)
  rcases Nat.lt_or_ge u d with more|stop
  · obtain ⟨q,best,run⟩ := foldRun (d := d-u) pos unit cap go.lo go.hi
      (Nat.le_trans go.top top) go.child task combine (foldBody one)
    have e := go.next more
    rw [e] at known z test
    have v := Work.same b (foldBody one) (V.pair (tab H 0 (env w (s+i+width (d-u)) (s+width d))) cur)
    have low : a ≤ s+i+width (d-u) := Nat.le_of_lt go.hi
    obtain ⟨j,other,w⟩ := task _ _ low known (foldBody one)
    have ans := (v.L.fork v.R.R.R.R).use w
    have k' := count_fewer pos more
    refine ⟨_,combine _ _ _ _ best other low go.top,?_⟩
    exact (Work.enter (z.use (test.onWire more ((v.R.use run.again).best ans)))).weaken
      (by unfold foldTime; rw [←k',Nat.succ_mul (levelCount (d-u) u)]; omega)
  · have e := go.last stop
    rw [e] at known z test
    have v := Work.same b (foldBody one) (V.pair (tab H 0 (env w a (s+width d))) cur)
    obtain ⟨j,best,w⟩ := task _ _ (Nat.le_refl _) known (foldBody one)
    have small : 1 ≤ levelCount d u := Nat.succ_pos _
    have cost := Nat.mul_le_mul_right (k+1) small
    refine ⟨_,best,?_⟩
    exact (Work.enter (z.use (test.offWire (Nat.not_lt.mpr stop)
      ((v.L.fork v.R.R.R.R).use w)))).weaken (by unfold foldTime; omega)
termination_by d
decreasing_by omega

theorem unionRight (u : Best a c (reward N f (env w p m)) i)
    (z : Best a c (reward N f (env w m r)) j) (pm : p ≤ m) (mr : m ≤ r) :
    Best a c (reward N f (env w p r)) (max i j) := by
  obtain ⟨⟨h,ah,hc,fh⟩,hi⟩ := u
  obtain ⟨⟨l,al,lc,fl⟩,hj⟩ := z
  unfold reward at *
  constructor
  · rcases Nat.le_total i j with le|le
    · refine ⟨l,al,lc,?_⟩
      have := hi l al lc
      simp only [env_split w pm mr]; omega
    · refine ⟨h,ah,hc,?_⟩
      have := hj h ah hc
      simp only [env_split w pm mr]; omega
  · intro h lo up
    have := hi h lo up
    have := hj h lo up
    simp only [env_split w pm mr]; omega

theorem onlyLeft (ac : a ≤ c) (hf : Up f) (hg : Up g) (zero : g (N-a) = 0) :
    Best a c (reward N f g) (f c) := by
  have right : ∀ i, a ≤ i → reward N f g i = f i := by
    intro i ai
    have := hg (N-i) (N-a) (by omega)
    unfold reward; omega
  exact ⟨⟨c,ac,Nat.le_refl _,right c ac⟩,fun i lo hi => by rw [right i lo]; exact hf _ _ hi⟩

theorem extendBest (ac : a ≤ N-y) (cy : N-y ≤ c) (hf : Up f)
    (same : ∀ i, i ≤ N → g i = score w y i)
    (best : Best a (N-y) (reward N f (score w y)) j) :
    Best a c (reward N f g) (max (f c) j) := by
  have left : ∀ i, reward N f g i = reward N f (score w y) i := by
    intro i; unfold reward; rw [same _ (Nat.sub_le ..)]
  have right : ∀ i, N-y ≤ i → reward N f g i = f i := by
    intro i hi
    rw [left,reward,cap_zero w (by omega : N-i ≤ y),Nat.add_zero]
  obtain ⟨⟨i,lo,hi,h⟩,b⟩ := best
  constructor
  · rcases Nat.le_total (f c) j with le|le
    · exact ⟨i,lo,by omega,by rw [left,h,Nat.max_eq_right le]⟩
    exact ⟨c,by omega,Nat.le_refl _,by rw [right c cy,Nat.max_eq_left le]⟩
  intro r l u
  rcases Nat.le_total r (N-y) with le|le
  · rw [left]; exact Nat.le_trans (b r l le) (Nat.le_max_right ..)
  rw [right _ le]
  exact Nat.le_trans (hf r c u) (Nat.le_max_left ..)

end RangeLIS.Blocks

/-!
Score one pair of first-letter bands. Clip the active vertical range at the
recovered right floor and retain the all-left candidate separately.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def board (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H) :=
  V.pair (drawer H t.u t.k t.D S v) (dossier t H T ys)

def pairKey (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (a c : Nat) (f : Curve) :=
  V.pair (board H t S v T ys) (.pair (.pair (.num a) (.num c)) (surface H f))

def playBand : Code :=
  let key := arg.R.R
  let size := key.L.L.R.L
  let N := size.L
  let y := arg.L.R.L
  let g := arg.L.R.R
  let a := key.R.L.L
  let race := key.L.fork (arg.L.L.fork (key.R.R.fork g))
  let right := ((size.fork g).fork (N.minus a)).seq fastRead
  let gain := (right.minus y).larger ((race.seq tournament).minus (N.plus y))
  Code.test (a.less (N.minus y)) gain (lit 0)

def bandPair : Code :=
  let root := arg.R.L.L.R
  let left := ((root.L.fork arg.R.R.R).fork arg.R.R.L.R).seq fastRead
  let recov := (root.R.R.fork arg.L).seq recover
  left.larger (.test arg.L.L (recov.keep playBand) (lit 0))

def gainTime (H : Nat) (t : Tuning) := levelCount H t.u + tourCost H t
def pairTime (H : Nat) (t : Tuning) := levelCount H t.u + gainTime H t

structure Matchup (b : Budget) (H : Nat) (t : Tuning) (S : Strip) (v T : V)
    (fs rs gs zs : List Curve) (ys : Archive H) (w : List Nat) (x a c : Nat) : Prop where
  ok : Tuned H t
  group : GroupSize H t.k
  pos : 0 < t.u
  base : Supplied b H S v
  stock : Collected b H t S v fs rs gs zs T ys
  shape : S.last ≤ S.word.length
  size : w.length ≤ width H
  row : x < width H
  range : a < c
  limit : c ≤ width H

variable {H x y a c s l p q r : Nat} {b : Budget} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {w : List Nat}

namespace Matchup

variable (h : Matchup b H t S v T fs rs gs zs ys w x a c)
include h

theorem capacity : width H ≤ b.cap := by have := h.base.capacity; omega

theorem gain (floor : a ≤ s) (left : Holds H fs (env w s l))
    (active : a < width H-y) (low : width H-c ≤ y) (ry : y < width H) (rx : r ≤ x)
    (same : ∀ i, i ≤ width H → env (S.row x) p q i = score (S.row r) y i)
    (right : Holds H zs (S.right r y)) (u : Code) :
    ∃ z, Best a c (reward (width H) (env w s l) (env (S.row x) p q)) (max (env w s l c) z) ∧
      Work b u playBand (.pair (recovered H S r y)
        (.pair (surface H (env (S.row x) p q)) (pairKey H t S v T ys a c (env w s l))))
        (.num z) (gainTime H t) := by
  let f := env w s l
  let g := S.right r y
  have rich : Race b H t S v T fs rs gs zs ys f r y :=
    ⟨h.ok,h.group,h.pos,h.base,h.stock,env_up w s l,env_size h.size _ _,
      Nat.lt_of_le_of_lt rx h.row,Nat.le_of_lt ry,left,right⟩
  obtain ⟨i,win,work⟩ := rich.tour (env_zero ..) u
  have best := decode_best (c := width H-y) (u := S.row r) floor (Nat.le_of_lt active)
    (Nat.sub_le _ _) (x := i) (r := l) (w := w) (by rw [Nat.sub_sub_self (Nat.le_of_lt ry)]; exact win)
  rw [show width H-(width H-y) = y by omega] at best
  have full := extendBest (Nat.le_of_lt active) (by omega : width H-y ≤ c) (env_up w s l) same best
  have w := Work.same b u (V.pair (recovered H S r y)
    (.pair (surface H (env (S.row x) p q)) (pairKey H t S v T ys a c (env w s l))))
  have key := w.R.R
  have size := key.L.L.R.L
  have N := size.L
  have race := key.L.fork (w.L.L.fork (key.R.R.fork w.L.R.R))
  have read := ((size.fork w.L.R.R).fork (N.minus key.R.L.L)).use
    (rich.readRight (Nat.sub_le _ a) u)
  have sum := N.plus w.L.R.L (by have := h.base.capacity; omega)
  have run := (read.subtract w.L.R.L).best ((race.use work).subtract sum)
  refine ⟨_,full,key.R.L.L.lt (N.minus w.L.R.L) active ?_⟩
  unfold decodeBest
  rw [show width H-(width H-y) = y by omega]
  exact run

theorem pair (floor : a ≤ s) (left : Holds H fs (env w s l)) (high : width H-c ≤ p)
    (band : Holds H rs (env (S.row x) p q)) (u : Code) :
    ∃ z, Best a c (reward (width H) (env w s l) (env (S.row x) p q)) z ∧
      Work b u bandPair (.pair (surface H (env (S.row x) p q))
        (pairKey H t S v T ys a c (env w s l))) (.num z) (pairTime H t) := by
  let f := env w s l
  let g := env (S.row x) p q
  let arg0 := V.pair (surface H g) (pairKey H t S v T ys a c f)
  have hf := env_up w s l
  have hg := env_up (S.row x) p q
  have ac := Nat.le_of_lt h.range
  have hot : Routed b H t.u f := by
    obtain ⟨r,m,eq⟩ := left
    exact (h.stock.supply.read _ ⟨r,List.mem_append.mpr (.inl m),eq⟩).1
  have read := fastReadRun h.base.hp h.capacity h.pos hot hf
    (Nat.le_trans (env_size h.size s l) h.capacity) h.limit u
  rw [show f 0 = 0 from env_zero ..,Nat.sub_zero] at read
  have e := Work.same b u arg0
  have root := e.R.L.L.R
  have base := ((root.L.fork e.R.R.R).fork e.R.R.L.R).use read
  have total : Wire b u arg.L.L arg0 (.num (g (width H))) := by
    have z : mass H 0 g = g (width H) := by unfold mass g; rw [Nat.zero_add,env_zero,Nat.sub_zero]
    exact e.L.tabMass.out (congrArg V.num z)
  by_cases pos : 0 < g (width H)
  · obtain ⟨r,y,fy,ry,rx,same,right,pre⟩ := h.stock.bands.realize h.base h.shape h.row pos band
    have recov := (root.R.R.fork e.L).use (pre u)
    by_cases active : a < width H-y
    · obtain ⟨z,best,score⟩ := h.gain floor left active (Nat.le_trans high fy) ry rx same right u
      have ask := total.nz (r := lit 0) (Nat.ne_of_gt pos) (recov.keep score)
      refine ⟨_,best,(base.best ask).weaken ?_⟩
      simp only [pairTime,Nat.zero_add]; exact Nat.le_refl _
    · have empty : g (width H-a) = 0 := by
        rw [show g (width H-a) = _ from same _ (Nat.sub_le _ _),cap_zero _ (by omega)]
      have b0 := onlyLeft ac hf hg empty
      have w := Work.same b u (.pair (recovered H S r y) arg0)
      have key := w.R.R
      have N := key.L.L.R.L.L
      have ans : Wire b u playBand (.pair (recovered H S r y) arg0) (.num 0) :=
        key.R.L.L.ge (N.minus w.L.R.L) (Nat.le_of_not_lt active) Work.zero
      refine ⟨_,b0,?_⟩
      have v := base.best (total.nz (Nat.ne_of_gt pos) (r := lit 0) (recov.keep ans))
      rw [Nat.max_zero] at v
      exact v.weaken (Nat.le_add_right ..)
  have z : g (width H) = 0 := Nat.eq_zero_of_not_pos pos
  have zr : g (width H-a) = 0 := by
    have e : g (width H-a) ≤ g (width H) := hg _ _ (Nat.sub_le ..)
    omega
  have b0 := onlyLeft ac hf hg zr
  let mid := ((arg.R.L.L.R.R.R.fork arg.L).seq recover).keep playBand
  have v := base.best ((total.out (congrArg V.num z)).iszero (q := mid) Work.zero)
  rw [Nat.max_zero] at v
  exact ⟨_,b0,v.weaken (Nat.le_add_right ..)⟩

end Matchup

end RangeLIS.Blocks

/-!
Distribute the maximum over the left and reflected right bands.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def pairContext (H : Nat) (t : Tuning) (S : Strip) (v T : V)
    (ys : Archive H) (x a c : Nat) :=
  V.pair (.pair (board H t S v T ys) (.pair (.num a) (.num c)))
    (.pair (index H (S.row x) 0 H) (trunk H t.u))

def startPairs : Code :=
  let data := arg.R.L
  let N := data.L.L.R.L.L
  let key := data.L.fork (data.R.fork arg.L)
  let range := (N.minus data.R.R).fork N
  arg.R.R.L.fork (range.fork (arg.R.R.R.fork key))

def rowPairs := startPairs.seq (foldBands bandPair)
def allSides := foldBands rowPairs

def allSidesTime (H : Nat) (t : Tuning) :=
  foldTime t.u H (foldTime t.u H (pairTime H t))

variable {H x a c l s : Nat} {b : Budget} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {w : List Nat}

namespace Matchup

variable (h : Matchup b H t S v T fs rs gs zs ys w x a c)
include h

theorem inner (hot : Offered b H t.u rs (S.row x) 0 H)
    (floor : a ≤ s) (left : Holds H fs (env w s l)) (u : Code) :
    ∃ z, Best a c (reward (width H) (env w s l) (score (S.row x) (width H-c))) z ∧
      Work b u rowPairs (.pair (surface H (env w s l)) (pairContext H t S v T ys x a c))
        (.num z) (foldTime t.u H (pairTime H t)) := by
  let P := fun g => Best a c (reward (width H) (env w s l) g)
  have first : 1 ≤ b.cap := by have := h.base.hp; omega
  have high : width H-c < 0+width H := by have := h.range; have := h.limit; omega
  obtain ⟨z,best,run⟩ := foldRun (P := P) h.pos first h.capacity (Nat.zero_le _) high
    (by omega) hot (fun _ _ f l => h.pair floor left f l)
    (fun _ _ _ _ i j => unionRight i j) u
  have ok : Bounded (width H) (S.row x) := h.base.values.part _ _
  have full : env (S.row x) (width H-c) (width H) = score (S.row x) (width H-c) :=
    funext (env_score (fun i mem => (ok i mem).2) _)
  rw [Nat.zero_add,full] at best
  have e := Work.same b u (.pair (surface H (env w s l)) (pairContext H t S v T ys x a c))
  have data := e.R.L
  have N := data.L.L.R.L.L
  have key := data.L.fork (data.R.fork e.L)
  have range := (N.minus data.R.R).fork N
  have start := e.R.R.L.fork (range.fork (e.R.R.R.fork key))
  exact ⟨z,best,start.use run⟩

theorem solve (valid : Bounded (width H) w)
    (left : Offered b H t.u fs w 0 H)
    (right : Offered b H t.u rs (S.row x) 0 H) (u : Code) :
    ∃ z, Best a c (reward (width H) (score w a) (score (S.row x) (width H-c))) z ∧
      Work b u allSides (groupPath H t.u w 0 H a (pairContext H t S v T ys x a c))
        (.num z) (allSidesTime H t) := by
  let P := fun f => Best a c (reward (width H) f (score (S.row x) (width H-c)))
  have first : 1 ≤ b.cap := by have := h.base.hp; omega
  have high : a < 0+width H := by have := h.range; have := h.limit; omega
  obtain ⟨z,score,run⟩ := foldRun (P := P) h.pos first h.capacity (Nat.zero_le _) high
    (by omega) left (fun _ _ f l => h.inner right f l)
    (fun _ _ _ _ i j => Best.unionEnv i j) u
  have full : env w a (width H) = RangeLIS.score w a :=
    funext (env_score (fun i mem => (valid i mem).2) _)
  rw [Nat.zero_add,full] at score
  exact ⟨z,score,run⟩

end Matchup

def joinSides : Code :=
  let data := arg.R.L.R
  let rect := arg.R.R
  let left := data.R
  let strip := data.L.R.R.R
  let sh := left.L.L
  let trunk := trunkCode arg.L.L sh
  let A := (left.L.fork (rect.L.L.fork left.R.R)).seq windowCode
  let n := strip.L.R.R.L
  let B := (strip.L.fork ((n.minus rect.L.R).fork strip.R.R)).seq windowCode
  let key := (sh.R.L.fork arg.L.L).fork data.L.R.R
  let board := (arg.R.L.L.L.L.fork key).fork arg.L.R
  let ctx := (board.fork rect.R).fork (B.fork trunk)
  A.fork ((rect.R.L.fork sh.R.L).fork (trunk.fork ctx))

def consultSplit := (arg.L.seq install).keep (joinSides.seq allSides)

variable {L X R r : Nat} {A : List Nat} {F : V}

theorem consultRun (src : Situated b.cap H t A F) (hot : Accessible b H t A F L X R)
    (lo : L ≤ l) (lx : l < X) (xr : X ≤ r) (hi : r ≤ R) (endp : R ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    Work b p consultSplit (.pair (atSplit H t A F L X R) (bounds l r a c))
      (.num (box A l r a c)) (allSidesTime H t) := by
  let S := fromRight H A X R
  let v := view H A.length F
  let f := score (part A l X) a
  let g := score (part (reflect (width H) A) (A.length-r) (A.length-X)) (width H-c)
  have size := src.order
  obtain ⟨T,ys,⟨U,W,fs,rs,gs,zs,leftS,rightS,base,stock⟩,enter⟩ := hot
  have first := (leftS.hist _ lo (Nat.le_of_lt lx)).2
  have held := leftS.all _ lo (Nat.le_of_lt lx)
  have bi := Nat.sub_le_sub_left hi A.length
  have bx := Nat.sub_le_sub_left xr A.length
  have second := (rightS.hist _ bi bx).2
  have offered := rightS.all _ bi bx
  have eq : S.row (r-X) = part (reflect (width H) A) (A.length-r) (A.length-X) := by
    change part _ (max (A.length-R) (A.length-X-(r-X))) _ = _
    rw [show max (A.length-R) (A.length-X-(r-X)) = A.length-r by omega]
    rfl
  have m : Matchup b H t S v T fs rs gs zs ys (part A l X) (r-X) a c :=
    ⟨src.ok,src.groups,src.jump,base,stock,by simp [S,fromRight],
      Nat.le_trans (part_sub ..).length_le size,by omega,ac,top⟩
  obtain ⟨z,best,run⟩ := m.solve (src.valid.part _ _) held (by rw [eq]; exact offered) p
  rw [eq] at best
  have peak : Peak f g H 0 0 a c z := by
    have f0 : f 0 = 0 := cap_zero _ (Nat.zero_le _)
    have g0 : g 0 = 0 := cap_zero _ (Nat.zero_le _)
    unfold reward at best
    simpa only [Peak,Nat.zero_add,f0,g0,Nat.add_zero] using best
  have output := (peak.toSide rfl src.valid xr (by omega) (Nat.le_refl _) top).full
    (Nat.le_of_lt lx) xr (Nat.le_of_lt ac)
  rw [output,pairContext,eq] at run
  let y := V.pair (atSplit H t A F L X R) (bounds l r a c)
  have e := Work.same b p (V.pair (savedCut t.u (dossier t H T ys)) y)
  have data := e.R.L.R
  have rect := e.R.R
  have left := data.R
  have strip := data.L.R.R.R
  have sh := left.L.L
  have trunk := (e.L.L.fork sh.R.R).fork (sh.R.L.fork sh.L)
  have fst := (left.L.fork (rect.L.L.fork left.R.R)).use first.reframe
  have n := strip.L.R.R.L
  have snd := (strip.L.fork ((n.minus rect.L.R).fork strip.R.R)).use second.reframe
  have key := (sh.R.L.fork e.L.L).fork data.L.R.R
  have board := (e.R.L.L.L.L.fork key).fork e.L.R
  have ctx := (board.fork rect.R).fork (snd.fork trunk)
  have start := fst.fork ((rect.R.L.fork sh.R.L).fork (trunk.fork ctx))
  have get := (Work.same b p y).L.use (enter p)
  exact (get.keep (start.use run)).weaken (by rw [Nat.zero_add]; exact Nat.le_refl _)

def queryTree := selectSplit.seq consultSplit
def askTime (H : Nat) (t : Tuning) := selectCost H + allSidesTime H t

theorem queryTreeRun (src : Situated b.cap H t A F)
    (ready : Cached b arg populate (treeArgs H t A.length F 0 H))
    (pow : Powers b H) (fast : Shortcuts b H) (lr : l < r) (rr : r ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    Work b p queryTree (.pair (treeArgs H t A.length F 0 H) (bounds l r a c))
      (.num (box A l r a c)) (askTime H t) := by
  obtain ⟨L,X,R,lo,lx,xr,hi,endp,hot,select⟩ := selectRun src ready pow fast lr rr a c p
  exact select.seq (consultRun src hot lo lx xr hi endp ac top p)

end RangeLIS.Blocks

/-!
Compute the search dimensions with integer arithmetic from the input length.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def packetBase (s : Schedule) (H : Nat) := max 4 (wideLimit s H)
def tuning (s : Schedule) (H : Nat) : Tuning :=
  let B := packetBase s H
  let D := H/(B*B)+1
  ⟨knob (.wide s) H,D,H/B+1,D⟩

theorem packetBase_four (s : Schedule) (H : Nat) : 4 ≤ packetBase s H := Nat.le_max_left ..

theorem baseSmall (s : Schedule) (H : Nat) : packetBase s H ≤ wideLimit s H + 2 := by
  have := wideTwo s H
  unfold packetBase
  omega

theorem legalSize {H m : Nat} (pos : 0 < H) (big : 2 ≤ m) : H/m+1 ≤ H := by
  have : H/m ≤ H/2 := Nat.div_le_div_left big (by decide)
  omega

theorem tuned (s : Schedule) {H : Nat} (pos : 0 < H) : Tuned H (tuning s H) := by
  have B := packetBase_four s H
  have sq : 16 ≤ packetBase s H * packetBase s H := Nat.mul_le_mul B B
  refine ⟨Nat.succ_pos _,legalSize pos (by omega),Nat.succ_pos _,
    legalSize pos (by omega),Nat.succ_pos _,spanOK s pos,Nat.le_refl _,?_⟩
  have a := Nat.div_le_div_left (a := H) B (by decide)
  have b := Nat.div_le_div_left (a := H) sq (by decide)
  simp only [tuning]; omega

def setData : Code :=
  let D := (arg.R.quot (arg.L.times arg.L)).plus (lit 1)
  let m := (arg.R.quot arg.L).plus (lit 1)
  let w := D.seq (.fn arityBody)
  (w.fork w).fork ((m.seq (.fn arityBody)).fork D)

def parameterBody (s : Schedule) :=
  (wideCode s).keep ((((lit 4).larger arg.L).fork arg.R).seq setData)
def parameters (s : Schedule) := Code.fn (parameterBody s)

def parameterCost (H : Nat) := 16*(H+2)

variable {b : Budget} {H n : Nat} {A : List Nat} {F : V}

theorem packetBound (s : Schedule) (hp : 0 < H) :
    packetBase s H * packetBase s H ≤ 16*width H := by
  have top : wideLimit s H ≤ H+1 := (target_range (.wide s) hp).2
  have sq := Nat.mul_le_mul top top
  have := square_fit H
  have hw : H+1 ≤ width H := Nat.lt_two_pow_self
  unfold packetBase
  by_cases le : 4 ≤ wideLimit s H
  · rw [Nat.max_eq_right le]; omega
  · rw [Nat.max_eq_left (by omega)]; omega

theorem parameterRun (s : Schedule) (hp : 0 < H) (cap : 16*width H ≤ b.cap) (p : Code) :
    Work b p (parameters s) (.num H) ((tuning s H).features H).data (parameterCost H) := by
  let B := packetBase s H
  let t := tuning s H
  let f := parameterBody s
  have hb : H+1 ≤ width H := Nat.lt_two_pow_self
  have one := (show 1 ≤ b.cap by omega)
  have square : B*B ≤ b.cap := Nat.le_trans (packetBound s hp) cap
  have w := Work.same b f (V.pair (.num (wideLimit s H)) (.num H))
  have seed := ((Work.lit (by omega : 4 ≤ b.cap)).larger w.L).fork w.R
  have ok := tuned s hp
  have dc : t.D ≤ H := ok.height
  have mc : t.m ≤ H := ok.span
  have e := Work.same b f (V.pair (.num B) (.num H))
  have D := (e.R.quot (e.L.times e.L square)).plus (Work.lit one) (show t.D ≤ b.cap by omega)
  have m := (e.R.quot e.L).plus (Work.lit one) (show t.m ≤ b.cap by omega)
  have wide := D.use (arityRun (Nat.le_trans (width_mono dc) (by omega)) f)
  have cap' : width t.m ≤ b.cap := Nat.le_trans (width_mono mc) (by omega)
  have tags := (m.use (arityRun cap' f)).fork D
  have := square_fit H
  have first := wide_work (b := b) s hp (by omega) f
  refine (Work.enter (first.keep (seed.seq ((wide.fork wide).fork tags)))).weaken ?_
  unfold parameterCost tuneCost; omega

end RangeLIS.Blocks

/-!
Complete source executions with independent online calls on the fixed index.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def rootParams (sched : Schedule) : Code := (arg.L.L.L.L.L.seq (parameters sched)).fork arg
def root (sched : Schedule) := (accessRoot (.wide sched)).seq (rootParams sched)
def startSearches : Code :=
  let seed := arg.R.L.L.L.L.L
  let pair := seed.fork arg.R.L.L.L.L.R.L
  (seed.seq (.fn arityBody)).fork ((pair.seq seamTables).fork populate)
def blockSetup (sched : Schedule) := (root sched).seq (startSearches.seq (lit 0))

def blockAsk (sched : Schedule) : Code :=
  let q := arg.R.R.L
  let xs := (q.L.L.minus (lit 1)).fork q.L.R
  let ys := (q.R.L.minus (lit 1)).fork q.R.R
  ((root sched).fork (xs.fork ys)).seq queryTree

def construction (sched : Schedule) (H n : Nat) :=
  bootSteps H n + parameterCost H + (H+1+(seamCost H+treeTime H (tuning sched H) H))

structure Running (sched : Schedule) (b : Budget) (n H : Nat) (A : List Nat) (F : V) : Prop where
  length : A.length = n
  source : Situated b.cap H (tuning sched H) A F
  boot : Wire b arg (.fn (rootBodyCode (.wide sched))) (rootArgs n A)
    (divideArgs H (tuning sched H).gear A.length F 0 H)
  params : Wire b arg (parameters sched) (.num H) ((tuning sched H).features H).data
  warm : Cached b arg populate (treeArgs H (tuning sched H) A.length F 0 H)
  powers : Powers b H
  fast : Shortcuts b H

variable {sched : Schedule} {b : Budget} {H n : Nat} {F : V} {A : List Nat} {q : Rect}

theorem Running.ask (h : Running sched b n H A F) (ok : Legal n q) (p : Code) :
    Work b p (blockAsk sched) (input n A [q]) (.num (lenFor A q)) (askTime H (tuning sched H)) := by
  obtain ⟨l,lr,r,a,ac,c⟩ := ok
  have := h.length
  have := h.source.order
  have answer := queryTreeRun h.source h.warm h.powers h.fast
    (by omega : q.l-1 < q.r) (by omega) (by omega : q.a-1 < q.b) (by omega) p
  have e := Work.same b p (input n A [q])
  have one : 1 ≤ b.cap := by have := h.source.capacity; omega
  have w := e.R.R.L
  have boot := (e.L.fork e.R.L).use h.boot.reframe
  have z := Work.same b p (divideArgs H (tuning sched H).gear A.length F 0 H)
  have enter := boot.use ((z.L.L.L.L.L.use h.params.reframe).fork z)
  have x := (w.L.L.minus (Work.lit one)).fork w.L.R
  have y := (w.R.L.minus (Work.lit one)).fork w.R.R
  exact (enter.fork (x.fork y)).use answer

theorem executions (sched : Schedule) (perm : Permutation n A) :
    ∃ m i, Run (limit n) (blockSetup sched) (blockSetup sched) (input n A []) blank (.num 0) m i ∧
      i ≤ (construction sched (logN n) n+1)*(blockSetup sched).nodes ∧
      ∀ q, Legal n q → ∃ r j,
        Run (limit n) (blockAsk sched) (blockAsk sched) (input n A [q]) m (.num (lenFor A q)) r j ∧
        j ≤ (askTime (logN n) (tuning sched (logN n))+1)*(blockAsk sched).nodes := by
  let H := logN n
  let t := tuning sched H
  let b0 : Budget := ⟨limit n,[]⟩
  obtain ⟨g,F,eq,src,enter⟩ := boot_steps (.wide sched) perm (blockSetup sched)
  subst g
  have hp := log_positive n
  have data : Situated (limit n) H t A F :=
    ⟨⟨src,hp,spanOK sched hp,by unfold limit rankDigits; omega⟩,tuned sched hp⟩
  have e := Work.same b0 (blockSetup sched) (input n A [])
  have x := Work.same b0 (blockSetup sched) (divideArgs H t.gear A.length F 0 H)
  have w := Work.same b0 (blockSetup sched) (treeArgs H t A.length F 0 H)
  have cap : 16*width H ≤ b0.cap := by
    change 16*width (logN n) ≤ 1024*(n+1)
    have := log_small n
    omega
  have small : width H ≤ b0.cap := by omega
  have gear := parameterRun sched hp cap (blockSetup sched)
  have select := (x.L.L.L.L.L.use gear).fork x
  have init := ((e.L.fork e.R.L).use enter).seq select
  have prep := populateRun (b := b0) data (by omega : 0+width H ≤ width H) (blockSetup sched)
  have load := w.R.L.L.L.L.L.use (arityRun small (blockSetup sched))
  have two : 2 ≤ b0.cap := by have : H+1 ≤ width H := Nat.lt_two_pow_self; omega
  have pair := w.R.L.L.L.L.L.fork w.R.L.L.L.L.R.L
  have cuts := pair.use (seamRun two small (blockSetup sched))
  have cold : Work b0 (blockSetup sched) (blockSetup sched) (input n A []) (.num 0) (construction sched H n) :=
    init.seq ((load.fork (cuts.fork prep)).seq Work.zero)
  obtain ⟨m,i,run,steps⟩ := cold.cold
  obtain ⟨K,_,full,hot⟩ := run.filled (CompleteCache.empty _)
  let b : Budget := ⟨limit n,K⟩
  have fresh := Work.same b (blockSetup sched) (input n A [])
  have warm := hot.cached.before.before.after (fresh.L.fork fresh.R.L)
  have boot := warm.result enter rfl
  have params := hot.cached.before.after ((fresh.L.fork fresh.R.L).use boot)
  have gear' := (Fast.recover params.fork.1 x.L.L.L.L.L rfl).result gear rfl
  have running := (Fast.recover hot.cached init rfl).before.fork
  have powers := powersReady (b := b) small (Fast.recover running.1 w.R.L.L.L.L.L rfl)
  have fast := seamReady (b := b) two small (Fast.recover running.2.fork.1 pair rfl)
  have ready : Running sched b n H A F :=
    ⟨perm.size,data,boot.reframe,gear'.reframe,running.2.fork.2.frame _,powers,fast⟩
  exact ⟨m,i,run,steps,fun q ok => full.run (ready.ask ok (blockAsk sched))⟩

end RangeLIS.Blocks
