module

public import RangeLIS.Dispatch

@[expose] public section

/-!
Tabulate the enclosing heights for lengths and adjacent positions.
A lookup uses at most two precomputed entries.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {b : Budget} {n l r a c h i s H : Nat} {t : Tuning} {A : List Nat} {F : V} {p : Code}

theorem populatedAt (src : Situated b.cap H t A F) (top : s+width h ≤ width H)
    (run : Cached b arg populate (treeArgs H t A.length F s h))
    (al : aligned (width h) s) (lo : s ≤ a) (hi : a+width i ≤ s+width h)
    (aa : aligned (width i) a) :
    Cached b arg populate (treeArgs H t A.length F a i) := by
  have low := heightOf (by omega : width i ≤ width h)
  induction h generalizing s with
  | zero =>
    have : i = 0 := by omega
    subst i
    have : a = s := by omega
    rwa [this]
  | succ h ih =>
    by_cases eq : i = h+1
    · subst i
      have : a = s := by omega
      rwa [this]
    have small : i ≤ h := by omega
    have wh := width_next h
    have sl := onSmaller al (Nat.le_succ h)
    obtain ⟨lh,rh⟩ := populatedBelow src top run
    rcases Nat.lt_or_ge a (s+width h) with left|right
    · exact ih (by omega) lh sl lo (aa.next (onSmaller sl.add small) left) small
    exact ih (by omega) rh sl.add right (by omega) small

def Powers (b : Budget) (H : Nat) :=
  ∀ i, i ≤ H → ∀ p, Wire b p (.fn arityBody) (.num i) (.num (width i))

theorem powersReady (cap : width H ≤ b.cap) (hot : Cached b p (.fn arityBody) (.num H)) :
    Powers b H := by
  intro i le q
  induction H generalizing p with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact (hot.result (arityRun cap _) rfl).reframe
  | succ H ih =>
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst i
      exact (hot.result (arityRun cap _) rfl).reframe
    have e := Work.same b arityBody (.num (H+1))
    have one := Nat.le_trans (width_pos _) cap
    have warm := (hot.body.yes e (Nat.succ_ne_zero H)).before.fork.1
    exact ih (Nat.le_trans (width_mono (Nat.le_succ H)) cap)
      (warm.after (e.minus (Work.lit one))).unroll (by omega)

def Encloses (l r h : Nat) := r ≤ baseAt (width h) l + width h

theorem encloses_mono (le : i ≤ h) (hit : Encloses l r i) : Encloses l r h := by
  obtain ⟨u,a,b⟩ := at_bounds (width_pos i) l
  obtain ⟨v,c,d⟩ := at_bounds (width_pos h) l
  exact Nat.le_trans hit (u.next (onSmaller v.add le) (by omega))

theorem prefix_limit (low : i ≤ H) (lt : l < width H) :
    baseAt (width i) l + width i ≤ width H := by
  obtain ⟨u,a,_⟩ := at_bounds (width_pos i) l
  exact u.next (alignedRoot low) (by omega)

def insidePair : Code :=
  let w := arg.R.seq (.fn arityBody)
  let top := (prefixCode arg.L.L w).plus w
  Code.test (top.less arg.L.R) (lit 0) (lit 1)

theorem insideTests (cap : width H ≤ b.cap) (pow : Powers b H)
    (lt : l < width H) (low : i ≤ H) (r : Nat) (p : Code) :
    Tests b p insidePair (.pair (.pair (.num l) (.num r)) (.num i)) (Encloses l r i) 0 := by
  have e := Work.same b p (.pair (.pair (.num l) (.num r)) (.num i))
  have w := e.R.use (pow i low p)
  have top := (prefixRun e.L.L w (by omega)).plus w (Nat.le_trans (prefix_limit low lt) cap)
  rcases Nat.lt_or_ge (baseAt (width i) l + width i) r with lo|hi
  · exact ⟨0,by unfold Encloses; omega,top.lt e.L.R lo Work.zero⟩
  exact ⟨1,by unfold Encloses; omega,top.ge e.L.R hi (Work.lit (Nat.le_trans (width_pos _) cap))⟩

structure Cross (n l r s h : Nat) : Prop where
  aligned : Fast.aligned (width h) s
  low : s ≤ l
  high : r ≤ s+width h
  left : l < pivot n s h
  right : pivot n s h ≤ r

theorem crosses (lr : l < r) (rn : r ≤ n) (nh : n ≤ width H)
    (z : First (Encloses l r) 0 H h) :
    Cross n l r (baseAt (width h) l) h := by
  have inc : Encloses l r h := by
    rcases Nat.eq_or_lt_of_le z.stop with eq|lt
    · rw [eq,Encloses]; omega
    exact z.hit lt
  obtain ⟨al,lo,hi⟩ := at_bounds (width_pos h) l
  refine ⟨al,lo,inc,?_,?_⟩
  all_goals
    unfold Encloses at inc
    cases h with
    | zero =>
      simp only [pivot,center,width_zero,baseAt,Nat.div_one,Nat.mul_one] at *
      omega
    | succ h =>
      rw [pivot,center_eq]
      have miss := z.skip h (Nat.zero_le _) (Nat.lt_succ_self _)
      unfold Encloses at miss
      have lower := onSmaller al (Nat.le_succ _)
      rw [width_next] at inc hi
      by_cases small : l < baseAt (width (h+1)) l + width h
      · rw [aligned_base lower ⟨lo,small⟩ (width_pos _)] at miss
        omega
      have top : l < baseAt (width (h+1)) l + width h + width h := by
        rw [width_next]; omega
      rw [aligned_base lower.add ⟨by omega,top⟩ (width_pos _)] at miss
      rw [width_next] at miss
      omega

theorem hitTop (rn : r ≤ width H) (h0 : First (Encloses l r) 0 H h) :
    Encloses l r h := by
  rcases Nat.eq_or_lt_of_le h0.stop with e|e
  · rw [e,Encloses]; omega
  exact h0.hit e

theorem subEncloses {i j : Nat} (a : l ≤ i) (d : i < j) (e : j ≤ r)
    (s : Encloses l r h) : Encloses i j h := by
  obtain ⟨al,lo,hi⟩ := at_bounds (width_pos h) l
  unfold Encloses at s ⊢
  rw [aligned_base al ⟨by omega,by omega⟩ (width_pos _)]
  omega

theorem fitsOrigin (s : Encloses l r h) : Encloses 0 (r-l) h := by
  have q := (at_bounds (width_pos h) l).2.1
  unfold Encloses at *
  omega

theorem seamCrossing (lr : l < m) (mr : m < r)
    (_lo : m ≤ l+width h) (hi : r ≤ l+width h)
    (al : aligned (width h) m) (sub : Encloses (m-1) (m+1) k) : Encloses l r k := by
  obtain ⟨b,lm,um⟩ := at_bounds (width_pos k) (m-1)
  unfold Encloses at sub
  have lower : h ≤ k := by
    by_cases z : k < h
    · have := b.next (onSmaller al (by omega : k ≤ h)) (by omega)
      omega
    omega
  have a := (onSmaller b lower).next al (by omega)
  have c := al.next (onSmaller b.add lower) (by omega)
  unfold Encloses
  rw [aligned_base b ⟨by omega,by omega⟩ (width_pos _)]
  omega

theorem oneBlock (first : First (Encloses 0 (r-l)) 0 H h)
    (inc : Encloses l r h) : First (Encloses l r) 0 H h :=
  ⟨first.start,first.stop,fun _ => inc,fun j u l m => first.skip j u l (fitsOrigin m)⟩

theorem doubleBlock (lr : l < r) (rr : r ≤ width H)
    (first : First (Encloses 0 (r-l)) 0 H h)
    (cut : m = baseAt (width h) l + width h) (cross : m < r)
    (adj : First (Encloses (m-1) (m+1)) 0 H k) : First (Encloses l r) 0 H k := by
  have inc := hitTop (by omega) first
  simp only [Encloses,baseAt,Nat.zero_div,Nat.zero_mul,Nat.zero_add] at inc
  obtain ⟨b,a,c⟩ := at_bounds (width_pos h) l
  have x : aligned (width h) m := cut.symm ▸ b.add
  refine ⟨adj.start,adj.stop,?_,?_⟩
  · exact fun _ => seamCrossing (by omega) cross (by omega) (by omega) x (hitTop (by omega) adj)
  · intro j u low t
    exact adj.skip j u low (subEncloses (by omega) (by omega) (by omega) t)

def tableEntry (H l r : Nat) := bracket (.pair (.num l) (.num r)) 0 H

def measure (H : Nat) := H+1+bisectCost (logN H) 0

theorem measureRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (lt : l < width H) (r : Nat) (p : Code) :
    ∃ h, First (Encloses l r) 0 H h ∧
      Work b p (bisectCode insidePair) (tableEntry H l r) (.num h) (measure H) := by
  have span : H-0 < width (logN H) := by have := log_cover H; omega
  have hc : H ≤ b.cap := by have : H+1 ≤ width H := Nat.lt_two_pow_self; omega
  obtain ⟨K,sz,w⟩ := (arityRun cap arg).share
  have pow := powersReady (b := ⟨b.cap,K++b.shared⟩) cap ⟨_,w⟩
  obtain ⟨i,h,work⟩ := bisect_work (P := Encloses l r) (v := .pair (.num l) (.num r))
    (b := ⟨b.cap,K++b.shared⟩) hp (Nat.zero_le _) hc span (fun _ _ _ a _ => encloses_mono a)
    insidePair p (fun _ _ low => insideTests (b := ⟨b.cap,K++b.shared⟩) cap pow lt (Nat.le_of_lt low) r _)
  exact ⟨i,h,(Work.pay (b := b) K work).weaken (Nat.add_le_add_right sz _)⟩

def entryInputs :=
  let top := (lit 0).fork arg.L
  let r := arg.R.plus (lit 1)
  let first := ((lit 0).fork r).fork top
  let second := ((arg.R.minus (lit 1)).fork r).fork top
  first.fork second

def prepEntry :=
  let test := bisectCode insidePair
  entryInputs.seq ((arg.L.seq test).fork (arg.R.seq test))

def seamTables := eachCode prepEntry

def seamArgs (H : Nat) := V.pair (.num H) (.num (width H))
def seamCost (H : Nat) := width H*(measure H+measure H+1)+1

def Measured (b : Budget) (H l r : Nat) :=
  ∃ h, First (Encloses l r) 0 H h ∧
    ∀ p, Wire b p (bisectCode insidePair) (tableEntry H l r) (.num h)

def Shortcuts (b : Budget) (H : Nat) :=
  ∀ i, i < width H → Measured b H 0 (i+1) ∧ Measured b H (i-1) (i+1)

theorem entryInputsRun (cap : width H ≤ b.cap) (lt : i < width H) (p : Code) :
    Wire b p entryInputs (.pair (.num H) (.num i))
      (.pair (tableEntry H 0 (i+1)) (tableEntry H (i-1) (i+1))) := by
  have e := Work.same b p (V.pair (.num H) (.num i))
  have top := Work.zero.fork e.L
  have one := Work.lit (f := p) (x := V.pair (.num H) (.num i)) (show 1 ≤ b.cap by omega)
  have r := e.R.plus one (by omega)
  exact ((Work.zero.fork r).fork top).fork (((e.R.minus one).fork r).fork top)

theorem seamRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (p : Code) :
    Work b p seamTables (seamArgs H) (.num 0) (seamCost H) := by
  apply each_work (m := width H) (d := measure H + measure H) (by omega)
  intro i lt
  obtain ⟨x,_,a⟩ := measureRun two cap (by have := width_pos H; omega : 0 < width H)
    (i+1) (eachBody prepEntry)
  obtain ⟨y,_,d⟩ := measureRun two cap (show i-1 < width H by omega) (i+1) (eachBody prepEntry)
  have k := Work.same b (eachBody prepEntry) (V.pair (tableEntry H 0 (i+1)) (tableEntry H (i-1) (i+1)))
  exact ⟨_,(entryInputsRun cap lt _).use ((k.L.use a).fork (k.R.use d))⟩

theorem seamReady (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (hot : Cached b p seamTables (seamArgs H)) : Shortcuts b H := by
  intro i lt
  have w := cached_each (m := width H) (cfg := .num H) (by omega) hot i lt
  let q := eachBody prepEntry
  have t := w.after (entryInputsRun cap lt q)
  obtain ⟨x,c,a⟩ := measureRun two cap (by exact width_pos H : 0 < width H) (i+1) q
  obtain ⟨y,g,d⟩ := measureRun two cap (show i-1 < width H by omega) (i+1) q
  have k := Work.same b q (V.pair (tableEntry H 0 (i+1)) (tableEntry H (i-1) (i+1)))
  exact ⟨⟨_,c,fun _ => ((t.fork.1.after k.L).result a rfl).reframe⟩,
    ⟨_,g,fun _ => ((t.fork.2.after k.R).result d rfl).reframe⟩⟩

def chooseAdjacent :=
  let r := arg.R.R.R.R
  let split := arg.L
  let adj := (split.minus (lit 1)).fork (split.plus (lit 1))
  let h := (adj.fork ((lit 0).fork arg.R.R.L)).seq (bisectCode insidePair)
  Code.test (split.less r) h arg.R.L

def heightCode :=
  let size := arg.R.R.minus arg.R.L
  let h := (((lit 0).fork size).fork ((lit 0).fork arg.L)).seq (bisectCode insidePair)
  let w := arg.L.seq (.fn arityBody)
  let split := (prefixCode arg.R.R.L w).plus w
  h.keep (split.keep chooseAdjacent)

def heightInput (H l r : Nat) := V.pair (.num H) (.pair (.num l) (.num r))

theorem heightRun (cap : width H ≤ b.cap) (pow : Powers b H) (fast : Shortcuts b H)
    (lr : l < r) (rr : r ≤ width H) (p : Code) :
    ∃ h, First (Encloses l r) 0 H h ∧ Wire b p heightCode (heightInput H l r) (.num h) := by
  have lN : l < width H := by omega
  have e := Work.same b p (heightInput H l r)
  obtain ⟨h,first,wire⟩ := (fast (r-l-1) (by omega)).1
  rw [show r-l-1+1 = r-l by omega] at first wire
  have fetch := ((Work.zero.fork (e.R.R.minus e.R.L)).fork (Work.zero.fork e.L)).use (wire p)
  let at' := V.pair (.num h) (heightInput H l r)
  let split := baseAt (width h) l + width h
  have s := Work.same b p at'
  have w := s.L.use (pow h first.stop p)
  have sum := (prefixRun s.R.R.L w (by omega)).plus w (Nat.le_trans (prefix_limit first.stop lN) cap)
  have z := Work.same b p (V.pair (.num split) at')
  by_cases left : split < r
  · obtain ⟨k,g,adj⟩ := (fast split (by omega)).2
    have one := Work.lit (f := p) (x := V.pair (.num split) at') (show 1 ≤ b.cap by omega)
    have pair := (z.L.minus one).fork (z.L.plus one (by omega))
    have get := (pair.fork (Work.zero.fork z.R.R.L)).use (adj p)
    exact ⟨k,doubleBlock lr rr first rfl left g,fetch.keep (sum.keep (z.L.lt z.R.R.R.R left get))⟩
  have inc := Nat.le_of_not_lt left
  exact ⟨h,oneBlock first inc,fetch.keep (sum.keep (z.L.ge z.R.R.R.R inc z.R.L))⟩

def selectSplit : Code :=
  let H := arg.L.R.L.L.L.L.L
  let h := (H.fork arg.R.L).seq heightCode
  let w := arg.L.seq (.fn arityBody)
  let s := prefixCode arg.R.R.L.L w
  let block := arg.R.L.R.L.fork (s.fork w)
  h.keep ((arg.R.L.L.fork (block.seq prepareSide)).fork arg.R.R)

def selectCost (_H : Nat) := 0

theorem selectRun (src : Situated b.cap H t A F)
    (ready : Cached b arg populate (treeArgs H t A.length F 0 H))
    (pow : Powers b H) (fast : Shortcuts b H) (lr : l < r) (rr : r ≤ A.length) (a c : Nat) (p : Code) :
    ∃ L X R, L ≤ l ∧ l < X ∧ X ≤ r ∧ r ≤ R ∧ R ≤ A.length ∧ Accessible b H t A F L X R ∧
      Work b p selectSplit (.pair (treeArgs H t A.length F 0 H) (bounds l r a c))
        (.pair (atSplit H t A F L X R) (bounds l r a c)) (selectCost H) := by
  have room := src.room (b := b)
  have size := src.order
  obtain ⟨i,h,work⟩ := heightRun room pow fast lr (Nat.le_trans rr size) p
  have hit := crosses lr rr size h
  have top := prefix_limit h.stop (by omega : l < width H)
  have root := populatedAt src (Nat.zero_add _ ▸ Nat.le_refl _ : 0+width H ≤ width H) ready
    (zero_aligned _) (Nat.zero_le _) (by rw [Nat.zero_add]; exact top) hit.aligned
  have hot := populatedHere src top root
  let x := V.pair (treeArgs H t A.length F 0 H) (bounds l r a c)
  have e := Work.same b p x
  have q := (e.L.R.L.L.L.L.L.fork e.R.L).use work
  have f := Work.same b p (V.pair (.num i) x)
  have w := f.L.use (pow i h.stop p)
  have s := prefixRun f.R.R.L.L w (by omega)
  have block := f.R.L.R.L.fork (s.fork w)
  have final := (f.R.L.L.fork (block.use (side_work src.toSource top p))).fork f.R.R
  exact ⟨_,_,_,Nat.le_trans (Nat.min_le_left ..) hit.low,hit.left,hit.right,
    Nat.le_min.mpr ⟨hit.high,rr⟩,Nat.min_le_right ..,hot,q.keep final⟩

end RangeLIS.Blocks

/-!
Sharing an active slot. Only the absolute interval and jump tab matter.
A constant additive shift preserves scores up to that same shift.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H k d e a s x y : Nat} {f g : Curve} {S : Strip} {vs : List V}

def crown (S : Strip) (H : Nat) (f : Curve) (x y s d : Nat) :=
  leader (S.field (width H) f) s (s+width d) x y

theorem crownWins (S : Strip) (H : Nat) (f : Curve) (x y s d : Nat) :
    Wins (S.field (width H) f x y) s (s+width d) (crown S H f x y s d) :=
  victor_ok _ (Nat.lt_add_of_pos_right (width_pos d))

theorem stillCrown (S : Strip) (H : Nat) (hf : Up f) (x y : Nat) (z : mass d s f = 0) :
    crown S H f x y s d = s := by
  apply (crownWins ..).unique
  have pos := width_pos d
  apply Wins.first _ _ (by omega)
  intro i mem
  have := mem.1
  have := mem.2
  have := hf (i+1) (s+width d) (by omega)
  have := hf i (i+1) (by omega)
  have := hf s i (by omega)
  have := hf s (s+1) (by omega)
  have g := padded_up (S.row x) y (width H-1-i) (width H-1-s) (by omega)
  unfold mass at z
  unfold Strip.field priority reward Strip.right ranked
  rw [ite_eq_right (by omega : ¬ f i < f (i+1))]
  omega

theorem rankSync (h : Alike f g s (s+width d)) (i : Nat)
    (lo : s ≤ i) (hi : i < s+width d) (N : Nat) : ranked N f i + g s = ranked N g i + f s := by
  have := h i lo (by omega)
  have := h (i+1) (by omega) hi
  unfold ranked
  split <;> split <;> omega

theorem crownSync (S : Strip) (H : Nat) (hf : Up f) (hg : Up g)
    (eq : tab d s f = tab d s g) (x y : Nat) :
    crown S H f x y s d = crown S H g x y s d := by
  have h := alike_of_tab hf hg eq
  have u := crownWins S H f x y s d
  have v := crownWins S H g x y s d
  apply Nat.le_antisymm (v.move u ?_) (u.move v ?_)
  all_goals
    intro i j lo le hi
    have := rankSync h i lo (by omega) (width H)
    have := rankSync h j (by omega) hi (width H)
    unfold Strip.field priority reward
    omega

theorem mass_nonzero (hf : Up f) (lo : s ≤ a) (hi : a+width e ≤ s+width d)
    (nz : mass e a f ≠ 0) : mass d s f ≠ 0 := by
  have := hf s a lo
  have := hf _ _ hi
  unfold mass at *; omega

theorem seenSlot (hf : Up f) (seen : Seen vs f d s) (al : aligned (width d) s)
    (lo : s ≤ a) (hi : a+width e ≤ s+width d) (aw : aligned (width e) a)
    (ep : 0 < e) (nz : mass e a f ≠ 0) :
    spanV e a f ∈ vs := by
  have low := heightOf (by omega : width e ≤ width d)
  induction d generalizing s with
  | zero => omega
  | succ d ih =>
    obtain ⟨root,L,R⟩ := seen (mass_nonzero hf lo hi nz)
    by_cases eq : e = d+1
    · subst e
      have : a = s := by omega
      rwa [this]
    have small : e ≤ d := by omega
    have wh := width_next d
    have sl := onSmaller al (Nat.le_succ d)
    rcases Nat.lt_or_ge a (s+width d) with left|right
    · exact ih L sl lo (aw.next (onSmaller sl.add small) left) small
    exact ih R sl.add right (by omega) small

theorem sameSlot (eq : spanV d s f = spanV e a g) :
    d = e ∧ s = a ∧ tab d s f = tab e a g := by
  simp only [spanV,V.pair.injEq,V.num.injEq] at eq
  exact ⟨width_inj eq.1.1,eq.1.2,eq.2⟩

variable {v : V} {b : Budget} {t : Tuning} {ys : List (Sheet H)}
  {fs gs : List Curve}

theorem slotLookup (paths : PathData S H t.u t.k t.D v fs b ys gs) (hf : Up f)
    (on : Holds H fs f) (al : aligned (width d) s) (top : s+width d ≤ width H)
    (dp : 0 < d) (nz : mass d s f ≠ 0) :
    ∃ g, Up g ∧ tab d s f = tab d s g ∧ PerSlot S H t.u t.k t.D v g s d top b ys gs := by
  obtain ⟨vs,seen,lookup⟩ := paths
  have root := seenSlot hf (seen f on) (zero_aligned _) (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact top) al dp nz
  obtain ⟨e,a,g,z,h,hg,w⟩ := lookup _ root
  obtain ⟨rfl,rfl,eq⟩ := sameSlot h
  exact ⟨g,hg,eq,w dp al⟩

end RangeLIS.Blocks

/-!
Start a group of search levels from the stored row list and guide panels.
-/

namespace RangeLIS.Blocks
open Code

open Fast

structure Race (b : Budget) (H : Nat) (t : Tuning) (S : Strip) (v T : V)
    (fs rs gs zs : List Curve) (ys : Archive H) (f : Curve) (x y : Nat) : Prop where
  ok : Tuned H t
  group : GroupSize H t.k
  pos : 0 < t.u
  base : Supplied b H S v
  stock : Collected b H t S v fs rs gs zs T ys
  hf : Up f
  bound : f (width H) ≤ width H
  hx : x < width H
  hy : y ≤ width H
  left : Holds H fs f
  right : Holds H zs (S.right x y)

def raceData (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (f : Curve) (x y : Nat) :=
  V.pair (.pair (drawer H t.u t.k t.D S v) (dossier t H T ys))
    (.pair (.num x) (.pair (surface H f) (surface H (S.right x y))))

def raceArgs (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (f : Curve) (x y s d : Nat) :=
  V.pair (raceData H t S v T ys f x y) (spanV d s f)

def rowNumber : Code :=
  let size := arg.R.L.L.R.L
  let key := (size.L.fork (arg.L.seq (.fn rowList))).fork size.R
  ((key.fork arg.R.R.L).fork size.L).seq (.fn dueBody)

def beginZoom : Code :=
  let slot := arg.R.L
  let game := arg.R.R
  let key := game.L.L
  let hdr := key.R.L.fork (key.L.fork game.R.R.R)
  let context := hdr.fork ((slot.L.fork arg.L).fork game.L.R)
  let s := slot.R.L
  let w := slot.R.R.L
  let cur := s.fork (context.fork (w.fork (s.fork slot.R.R.R)))
  w.fork (cur.seq (zoom (getFrame fastCrop)))

def focus : Code :=
  let view := (arg.L.L.L.fork arg.R).seq (.fn buildRegion)
  (view.fork arg.L).seq (rowNumber.keep beginZoom)

def focusCost (H : Nat) (t : Tuning) :=
  let z := frameTime H t.u (levelCount H t.u) (t.decisions H)
  levelCount H t.u + zoomCost z (levelCount t.k t.D)

def LocatedPair (S : Strip) (H : Nat) (f : Curve) (x y s d e i j : Nat) :=
  InBand s (s+width d) i ∧ InBand s (s+width d) j ∧
  (Twin (width e) (crown S H f x y s d) i ∨ Twin (width e) (crown S H f x y s d) j)

variable {b : Budget} {H x y s d : Nat} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {f g : Curve}

namespace Race

variable (h : Race b H t S v T fs rs gs zs ys f x y)
include h

theorem capacity : width H ≤ b.cap := by have := h.base.capacity; omega

theorem rightRead : Routed b H t.u (S.right x y) ∧ StoredWords b H t.D ys.plain (S.right x y) := by
  obtain ⟨r,m,eq⟩ := h.right
  exact h.stock.supply.read _ ⟨r,List.mem_append.mpr (.inr m),eq⟩

theorem leftRead : Routed b H t.u f := by
  obtain ⟨r,m,eq⟩ := h.left
  exact (h.stock.supply.read _ ⟨r,List.mem_append.mpr (.inl m),eq⟩).1

theorem focusRun (al : aligned (width d) s) (top : s+width d ≤ width H)
    (dp : 0 < d) (nz : mass d s f ≠ 0) (p : Code) :
    ∃ i j, LocatedPair S H f x y s d (endLevel t.k d) i j ∧
      Work b p focus (raceArgs H t S v T ys f x y s d)
        (.pair (.num (width (endLevel t.k d))) (.pair (.num i) (.num j))) (focusCost H t) := by
  obtain ⟨g,hg,eq,ctx,enter,xs,plan⟩ := slotLookup (t := t) h.stock.paths h.hf h.left al top dp nz
  let e := endLevel t.k d
  let C := slotGame S H g s d top
  have two := h.base.hp
  have one : 1 ≤ b.cap := by omega
  obtain ⟨X,m,cg,due⟩ := dueQuery (C := C) one h.capacity plan.ready h.pos plan.rows h.hx h.hy p
  obtain ⟨guides,samples⟩ := plan.done X m
  obtain ⟨routed,words⟩ := h.rightRead
  have data : FrameData b C t.D t.m t.d e X x y t.u ctx T gs zs ys fastCrop
      (levelCount H t.u) (t.decisions H) :=
    ⟨⟨h.pos,one,h.capacity,cg.1,h.right,samples,h.stock.supply.book⟩,
      h.ok.feasible (by have := h.base.capacity; omega),h.ok.levels,h.stock.search,guides,
      words,h.stock.locate x y h.right,fastCropRun two h.capacity h.pos routed⟩
  have window : Window C e s d := ⟨Nat.le_refl _,Nat.le_refl _,al,Nat.sub_le ..⟩
  have pending : Pending C (width e) x y s (s+width d) s :=
    ⟨⟨Nat.le_refl _,Nat.lt_add_of_pos_right (width_pos d)⟩,.inr (C.mem x y)⟩
  have fuel : d-e ≤ levelCount t.k t.D*t.D := by
    rw [Nat.mul_comm]
    apply Nat.le_trans _ (count_ge h.ok.levels)
    have := stride_le t.k d
    unfold e endLevel
    omega
  obtain ⟨i,j,ends,move⟩ := zoomRun (C := C) (b := b) h.capacity cg data.frames window pending fuel p
  have ok : LocatedPair S H f x y s d e i j := by
    unfold LocatedPair
    rw [crownSync S H h.hf hg eq]
    exact ends
  let r := raceData H t S v T ys f x y
  let a := V.pair (region C ctx e d) r
  have q := Work.same b p (raceArgs H t S v T ys f x y s d)
  have slot : spanV d s f = spanV d s g := by rw [spanV,spanV,eq]
  have view := (q.L.L.L.fork (q.R.out slot)).use (enter p)
  have u := Work.same b p a
  have size := u.R.L.L.R.L
  have key := (size.L.fork (u.L.use (plan.scan p))).fork size.R
  have row := ((key.fork u.R.R.L).fork size.L).use due
  have w := Work.same b p (.pair (.num X) a)
  have slot := w.R.L
  have game := w.R.R
  have key := game.L.L
  have hdr := key.R.L.fork (key.L.fork game.R.R.R)
  have all := hdr.fork ((slot.L.fork w.L).fork game.L.R)
  have start := slot.R.L
  have size := slot.R.R.L
  have cur := start.fork (all.fork (size.fork (start.fork slot.R.R.R)))
  have result := size.fork (cur.use move)
  rw [Nat.zero_add] at result
  exact ⟨i,j,ok,(view.fork q.L).use (row.keep result)⟩

end Race

end RangeLIS.Blocks

/-!
Compute and compare exact priorities using three radix prefix sums per site.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def evaluate : Code :=
  let size := arg.L.L.L.R.L
  let N := size.L
  let low := size.fork arg.L.R.R.L
  let rev := size.fork arg.L.R.R.R
  let first := (low.fork arg.R).seq fastRead
  let next := (low.fork (arg.R.plus (lit 1))).seq fastRead
  let last := (rev.fork ((N.minus (lit 1)).minus arg.R)).seq fastRead
  let boost := Code.test (arg.L.L.L.less arg.L.L.R) arg.R.L.L.L.R.L.L (lit 0)
  ((first.fork next).fork last).keep ((arg.L.L.R.plus boost).plus arg.L.R)

def evaluateCost (H u : Nat) :=
  levelCount H u + levelCount H u + levelCount H u

def decidePair : Code :=
  let i := arg.R.R.L
  let j := arg.R.R.R
  let tie := Code.test (i.less j) i j
  let choose := Code.test (arg.L.L.less arg.L.R) j (Code.test (arg.L.R.less arg.L.L) i tie)
  let a := (arg.L.fork arg.R.L).seq evaluate
  let b := (arg.L.fork arg.R.R).seq evaluate
  (a.fork b).keep choose

def prefer (P : Curve) (i j : Nat) :=
  if P i < P j then j else if P j < P i then i else if i < j then i else j

theorem preferMax {P : Curve} {s t w i j : Nat} (h : Wins P s t w) (u : InBand s t i)
    (v : InBand s t j) (one : w = i ∨ w = j) : prefer P i j = w := by
  have := h.best _ u
  have := h.best _ v
  have := h.tie _ u
  have := h.tie _ v
  rcases one with rfl|rfl <;> unfold prefer <;> (repeat' split) <;> omega

variable {b : Budget} {H x y i j : Nat} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {f : Curve}

namespace Race

variable (h : Race b H t S v T fs rs gs zs ys f x y)
include h

theorem readLeft (zero : f 0 = 0) (le : i ≤ width H) (p : Code) :
    Work b p fastRead (readInput H t.u i f) (.num (f i)) (levelCount H t.u) := by
  have call := fastReadRun h.base.hp h.capacity h.pos h.leftRead h.hf
    (Nat.le_trans h.bound h.capacity) le p
  rwa [zero,Nat.sub_zero] at call

theorem readRight (le : i ≤ width H) (p : Code) :
    Work b p fastRead (readInput H t.u i (S.right x y)) (.num (S.right x y i))
      (levelCount H t.u) := by
  have call := fastReadRun h.base.hp h.capacity h.pos h.rightRead.1 (padded_up _ _)
    (Nat.le_trans (padded_le ..) h.capacity) le p
  have eq : S.right x y 0 = 0 := padded_low _ (Nat.zero_le _)
  rwa [eq,Nat.sub_zero] at call

theorem evaluateRun (zero : f 0 = 0) (hi : i < width H) (p : Code) :
    Work b p evaluate (.pair (raceData H t S v T ys f x y) (.num i))
      (.num (S.field (width H) f x y i)) (evaluateCost H t.u) := by
  let r := raceData H t S v T ys f x y
  let a := V.pair r (.num i)
  let n := width H
  let z := S.right x y (n-1-i)
  have cap := h.capacity
  have one : 1 ≤ b.cap := by omega
  have w := Work.same b p a
  have size := w.L.L.L.R.L
  have low := size.fork w.L.R.R.L
  have rev := size.fork w.L.R.R.R
  have first := (low.fork w.R).use (h.readLeft zero (Nat.le_of_lt hi) p)
  have next := (low.fork (w.R.plus (Work.lit one) (by omega))).use (h.readLeft zero hi p)
  have last := (rev.fork ((size.L.minus (Work.lit one)).minus w.R)).use
    (h.readRight (by omega : n-1-i ≤ n) p)
  let data := V.pair (.pair (.pair (.num (f i)) (.num (f (i+1)))) (.num z)) a
  have q := Work.same b p data
  have boost : Wire b p (.test (arg.L.L.L.less arg.L.L.R) arg.R.L.L.L.R.L.L (lit 0)) data
      (.num (if f i < f (i+1) then n else 0)) := by
    split
    · exact q.L.L.L.lt q.L.L.R (by assumption) q.R.L.L.L.R.L.L
    exact q.L.L.L.ge q.L.L.R (by omega) Work.zero
  have := h.base.capacity
  have := h.hf (i+1) (width H) hi
  have := h.bound
  have := (show z ≤ n-1-i from padded_le ..)
  have add := q.L.L.R.plus boost (by unfold n; split <;> omega)
  have sum := add.plus q.L.R (by split <;> omega)
  exact ((first.fork next).fork last).keep sum

theorem decideRun (zero : f 0 = 0) (hi : i < width H) (hj : j < width H) (p : Code) :
    Work b p decidePair (.pair (raceData H t S v T ys f x y) (.pair (.num i) (.num j)))
      (.num (prefer (S.field (width H) f x y) i j)) (evaluateCost H t.u + evaluateCost H t.u) := by
  let r := raceData H t S v T ys f x y
  let a := V.pair r (.pair (.num i) (.num j))
  let q := S.field (width H) f x y
  have w := Work.same b p a
  have first := (w.L.fork w.R.L).use (h.evaluateRun zero hi p)
  have second := (w.L.fork w.R.R).use (h.evaluateRun zero hj p)
  have e := Work.same b p (V.pair (.pair (.num (q i)) (.num (q j))) a)
  refine (first.fork second).keep (u := 0) ?_
  change Work b p _ _ (.num (prefer q i j)) _
  unfold prefer
  split
  · exact e.L.L.lt e.L.R (by assumption) e.R.R.R
  apply e.L.L.ge e.L.R (by omega)
  split
  · exact e.L.R.lt e.L.L (by assumption) e.R.R.L
  apply e.L.R.ge e.L.L (by omega)
  split
  · exact e.R.R.L.lt e.R.R.R (by assumption) e.R.R.L
  exact e.R.R.L.ge e.R.R.R (by omega) e.R.R.R

end Race

end RangeLIS.Blocks

/-!
Two recursive calls per group suffice. A tied site always loses to the earlier one.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def childStart (i : Code) : Code :=
  let r := arg.R.L
  let w := arg.L.L
  let s := prefixCode i w
  let input := (r.L.L.R.L.fork r.R.R.L).fork (w.fork s)
  r.fork ((w.fork s).fork (input.seq fastCrop))

def combine : Code :=
  let a := (childStart arg.L.R.L).seq .again
  let c := (childStart arg.L.R.R).seq .again
  (arg.R.L.fork (a.fork c)).seq decidePair

def raceBody : Code :=
  let site := arg.R.L.R
  let more := arg.R.L.L.quot (lit 2)
  Code.test more (Code.test arg.R.R.L (focus.keep combine) site) site

def race := Code.fn raceBody

def raceTime (H : Nat) (t : Tuning) : Nat → Nat
  | 0 => 1
  | n+1 =>
    let cost := levelCount H t.u + raceTime H t n
    focusCost H t + (cost + cost + (evaluateCost H t.u + evaluateCost H t.u)) + 1

variable {b : Budget} {H x y s d a e i j n : Nat} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {f : Curve}

def subsite (e i : Nat) := baseAt (width e) i

structure Child (s d a e : Nat) : Prop where
  aligned : Fast.aligned (width e) a
  lo : s ≤ a
  hi : a+width e ≤ s+width d

theorem childFound (al : aligned (width d) s) (le : e ≤ d)
    (mem : InBand s (s+width d) i) : Child s d (subsite e i) e := by
  obtain ⟨g,lo,hi⟩ := at_bounds (width_pos e) i
  obtain ⟨l,r⟩ := mem
  refine ⟨g,?_,g.next (onSmaller al.add le) (by omega)⟩
  apply Nat.le_of_not_lt
  intro lt
  have := g.next (onSmaller al le) lt
  omega

theorem containsCrown (occ : Child s d (subsite e i) e)
    (same : Twin (width e) (crown S H f x y s d) i) :
    crown S H f x y s d = crown S H f x y (subsite e i) e := by
  obtain ⟨g,lo,hi⟩ := at_bounds (width_pos e) i
  have low := Nat.le_of_not_lt fun lt => (Nat.not_lt.mpr lo) ((same _ g).mp lt)
  have high := (same _ g.add).mpr hi
  exact ((crownWins S H f x y s d).shrink occ.lo occ.hi ⟨low,high⟩).unique (crownWins ..)

theorem regionMember (occ : Child s d a e) (S : Strip) (H : Nat) (f : Curve) (x y : Nat) :
    InBand s (s+width d) (crown S H f x y a e) := by
  have r := (crownWins S H f x y a e).mem
  exact ⟨Nat.le_trans occ.lo r.1,Nat.lt_of_lt_of_le r.2 occ.hi⟩

def contestStep (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (f : Curve) (x y s d e i j : Nat) :=
  V.pair (.pair (.num (width e)) (.pair (.num i) (.num j))) (raceArgs H t S v T ys f x y s d)

namespace Race

variable (h : Race b H t S v T fs rs gs zs ys f x y)
include h

theorem childRun {u : Code} {l : Nat} (top : s+width d ≤ width H)
    (occ : Child s d (subsite e l) e) (p : Code)
    (site : Wire b p u (contestStep H t S v T ys f x y s d e i j) (.num l)) :
    Work b p (childStart u) (contestStep H t S v T ys f x y s d e i j)
      (raceArgs H t S v T ys f x y (subsite e l) e) (levelCount H t.u) := by
  have endp := Nat.le_trans occ.hi top
  have height := heightOf (Nat.le_trans (Nat.le_add_left ..) endp)
  have get := fastCropRun h.base.hp h.capacity h.pos h.leftRead _ _ height occ.aligned endp p
  rw [tab_shift,Nat.add_zero] at get
  have cap : l ≤ b.cap := by
    have r := (at_bounds (width_pos e) l).2.2
    have := h.capacity
    unfold subsite at endp
    omega
  have w := Work.same b p (contestStep H t S v T ys f x y s d e i j)
  have r := w.R.L
  have a := prefixRun site w.L.L cap
  have m := w.L.L.fork a
  have key := (r.L.L.R.L.fork r.R.R.L).fork m
  have run := r.fork (m.fork (key.use get))
  rw [Nat.zero_add,Nat.zero_add] at run
  exact run

theorem combineRun (zero : f 0 = 0) (al : aligned (width d) s) (top : s+width d ≤ width H)
    (le : e ≤ d) (hit : LocatedPair S H f x y s d e i j)
    (descend : ∀ a, aligned (width e) a → a+width e ≤ width H →
      Work b raceBody race (raceArgs H t S v T ys f x y a e) (.num (crown S H f x y a e))
        (raceTime H t n)) :
    let cost := levelCount H t.u + raceTime H t n
    Work b raceBody combine (contestStep H t S v T ys f x y s d e i j)
      (.num (crown S H f x y s d)) (cost + cost + (evaluateCost H t.u + evaluateCost H t.u)) := by
  obtain ⟨x1,x2,one⟩ := hit
  have L := childFound al le x1
  have R := childFound al le x2
  have u := regionMember L S H f x y
  have rv := regionMember R S H f x y
  have result := preferMax (crownWins S H f x y s d) u rv
    (one.imp (containsCrown L) (containsCrown R))
  have w := Work.same b raceBody (contestStep H t S v T ys f x y s d e i j)
  have left := (h.childRun top L _ w.L.R.L).seq (descend _ L.aligned (Nat.le_trans L.hi top)).again
  have right := (h.childRun top R _ w.L.R.R).seq (descend _ R.aligned (Nat.le_trans R.hi top)).again
  have ask := h.decideRun zero (Nat.lt_of_lt_of_le u.2 top) (Nat.lt_of_lt_of_le rv.2 top) raceBody
  have step := w.R.L.fork (left.fork right)
  rw [Nat.zero_add] at step
  exact (step.seq ask).out (congrArg V.num result)

end Race

theorem raceTime_pos (H : Nat) (t : Tuning) (n : Nat) : 1 ≤ raceTime H t n := by
  cases n <;> simp [raceTime]

theorem Race.run (h : Race b H t S v T fs rs gs zs ys f x y)
    (zero : f 0 = 0) (al : aligned (width d) s) (top : s+width d ≤ width H)
    (depth : 0 < d → level t.k d + 1 ≤ n) (p : Code) :
    Work b p race (raceArgs H t S v T ys f x y s d)
      (.num (crown S H f x y s d)) (raceTime H t n) := by
  induction n using Nat.strongRecOn generalizing s d p with
  | ind n ih =>
    have w := Work.same b raceBody (raceArgs H t S v T ys f x y s d)
    have two := h.base.hp
    have test := w.R.L.L.quot (Work.lit two)
    cases d with
    | zero =>
      have z : width 0 / 2 = 0 := rfl
      have eq : crown S H f x y s 0 = s := by
        obtain ⟨l,r⟩ := (crownWins S H f x y s 0).mem
        rw [width_zero] at r; omega
      rw [eq]
      exact (Work.enter ((test.out (congrArg V.num z)).iszero w.R.L.R)).weaken (raceTime_pos ..)
    | succ d =>
      have size := Nat.ne_of_gt (width_pos d)
      have yes := test.out (congrArg V.num (width_half d))
      by_cases z : mass (d+1) s f = 0
      · rw [stillCrown S H h.hf x y z]
        have q := w.R.R.tabMass.out (congrArg V.num z)
        exact (Work.enter (yes.nz size (q.iszero w.R.L.R))).weaken (raceTime_pos ..)
      have span := depth (Nat.succ_pos _)
      cases n with
      | zero => omega
      | succ n =>
        let e := endLevel t.k (d+1)
        have low := heightOf (Nat.le_trans (Nat.le_add_left ..) top)
        have cover := Nat.le_trans (Nat.mul_le_mul_left 2 low) h.group.covers
        have fuel : 0 < e → level t.k e + 1 ≤ n := by
          intro pos
          have v : e + stride t.k (d+1) ≤ d+1 := by
            unfold e endLevel at *; omega
          have := level_step cover pos v
          omega
        obtain ⟨i,j,hit,focus⟩ := h.focusRun al top (Nat.succ_pos _) z raceBody
        have step := h.combineRun zero al top (Nat.sub_le ..) hit
          (fun a g l => ih n (Nat.lt_succ_self _) g l fuel _)
        exact Work.enter (yes.nz size (w.R.R.tabMass.nz z (focus.keep step)))

def tournament : Code :=
  let root := (arg.L.L.R.L.L.fork (lit 0)).fork arg.R.R.L
  let atBest := (arg.fork root).seq race
  (arg.fork atBest).seq evaluate

def tourCost (H : Nat) (t : Tuning) :=
  raceTime H t (level t.k H+1) + evaluateCost H t.u

theorem Race.tour (h : Race b H t S v T fs rs gs zs ys f x y)
    (zero : f 0 = 0) (p : Code) :
    ∃ i, Wins (priority (width H) f (S.right x y)) 0 (width H) i ∧
      Work b p tournament (raceData H t S v T ys f x y)
        (.num (priority (width H) f (S.right x y) i)) (tourCost H t) := by
  have win : Wins (priority (width H) f (S.right x y)) 0 (width H) (crown S H f x y 0 H) := by
    have v := crownWins S H f x y 0 H
    rw [Nat.zero_add] at v
    exact v
  have call := h.run (d := H) zero (zero_aligned _) (by rw [Nat.zero_add]; exact Nat.le_refl _) (fun _ => Nat.le_refl _) p
  have final := h.evaluateRun zero win.mem.2 p
  have w := Work.same b p (raceData H t S v T ys f x y)
  have root := (w.L.L.R.L.L.fork Work.zero).fork w.R.R.L
  have step := w.fork ((w.fork root).use call)
  rw [Nat.zero_add] at step
  exact ⟨_,win,step.seq final⟩

end RangeLIS.Blocks
