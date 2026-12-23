module

public import RangeLIS.Service

@[expose] public section

/-!
Choose a width and restrict construction to the slab containing the first question.
-/

namespace RangeLIS.Slab
open Code

variable {b : Budget} {H h n j i s : Nat} {A : List Nat} {p : Code} {k : Gear} {F : V}

/-- No slab smaller than four positions, except on a grid with just two. -/
def depth (H : Nat) := max (min H 2) (H - (target .batch H + 5*logN H))
def size (H : Nat) := width (depth H)
def count (H : Nat) := width (H-depth H)

theorem depth_le (H : Nat) : depth H ≤ H := by unfold depth; omega

theorem sized (H : Nat) : count H * size H = width H := by
  unfold count size width
  rw [←Nat.pow_add,Nat.sub_add_cancel (depth_le H)]

theorem size_le (H : Nat) : size H ≤ width H := width_mono (depth_le H)

theorem fitting (n : Nat) : (logN n+1)*(logN n+1) + 2 ≤ limit n ∧
    10*(logN n+1) ≤ limit n ∧ width (logN n) ≤ limit n ∧ 2*(n+1) ≤ limit n := by
  have := log_below n
  have := log_small n
  have := square_fit (logN n)
  unfold limit
  omega

def swellBody : Code :=
  .test arg.L (((arg.L.minus (lit 1)).fork (arg.R.plus arg.R)).seq .again) arg.R

theorem swell (hi : width (i+j) ≤ b.cap) (p : Code) :
    Work b p (.fn swellBody) (.pair (.num i) (.num (width j))) (.num (width (i+j))) (i+1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add]
    have e := Work.same b swellBody (.pair (.num 0) (.num (width j)))
    exact Work.enter (e.L.iszero e.R)
  | succ i ih =>
    have a : i+1+j = i+(j+1) := by omega
    rw [a] at hi ⊢
    have e := Work.same b swellBody (.pair (.num (i+1)) (.num (width j)))
    have two := Nat.le_trans (width_mono (Nat.le_add_left (j+1) i)) hi
    have one := Nat.le_trans (width_pos _) two
    rw [width_next] at two
    have u := (e.R.plus e.R two).out (congrArg V.num (width_next j).symm)
    have q := (e.L.minus (Work.lit one)).fork u
    exact Work.enter (e.L.nz (by omega) (q.use (ih hi).again))

def chooseWidth :=
  let top := (targetCode .batch).fork ((targetCode .quick).fork arg)
  let z := arg.R.R
  let a := arg.L.plus ((lit 5).times arg.R.L)
  let h := (z.minimum (lit 2)).larger (z.minus a)
  top.seq ((h.fork (lit 1)).seq (.fn swellBody))

theorem choose (cap : (H+1)*(H+1)+2 ≤ b.cap) (large : 10*(H+1) ≤ b.cap)
    (room : width H ≤ b.cap) (pos : 0 < H) (p : Code) :
    Work b p chooseWidth (.num H) (.num (size H)) (tuneCost H+tuneCost H+(depth H+1)) := by
  have e := Work.same b p (.num H)
  have init := (target_work .batch pos cap p).fork ((target_work .quick pos cap p).fork e)
  have w := Work.same b p (V.pair (.num (target .batch H)) (.pair (.num (logN H)) (.num H)))
  have z := w.R.R
  have bound : target .batch H ≤ H+1 := (target_range .batch pos).2
  have := log_below H
  have a := w.L.plus ((Work.lit (by omega : 5 ≤ b.cap)).times w.R.L (by omega)) (by omega)
  have h := (z.minimum (Work.lit (by omega : 2 ≤ b.cap))).larger (z.minus a)
  have ok : width (depth H+0) ≤ b.cap := Nat.le_trans (size_le H) room
  exact init.seq ((h.fork (Work.lit (by omega : 1 ≤ b.cap))).use (swell ok p))

def pickWidth := dimensionCode.L.seq chooseWidth
def pickCost (n : Nat) := 32*(logN n+1)

theorem pick (eq : b.cap = limit n) (p : Code) :
    Work b p pickWidth (.num n) (.num (size (logN n))) (pickCost n) := by
  obtain ⟨cap,large,room,two⟩ := fitting n
  rw [←eq] at cap large room two
  have e := dimension_work two p
  have t := e.L.seq (choose cap large room (log_positive n) p)
  exact t.weaken (by have := depth_le (logN n); unfold pickCost tuneCost; omega)

/-- A zero-based slab number. -/
def tile (D : Nat) (q : Rect) := (q.l-1)/D

theorem part_bounds {q : Rect} (ok : Legal n q)
    (cl : tile (size (logN n)) q = i) :
    i < count (logN n) ∧ i*size (logN n) ≤ q.l-1 ∧ q.l-1 < i*size (logN n)+size (logN n) := by
  have d : 0 < size (logN n) := width_pos _
  have le : q.l ≤ n := Nat.le_trans ok.2.1 ok.2.2.1
  have cap := log_cover n
  subst i
  refine ⟨(Nat.div_lt_iff_lt_mul d).mpr ?_,Nat.div_mul_le_self ..,?_⟩
  · rw [sized]; omega
  · unfold tile
    rw [←Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _)

theorem inside (small : i < count H) :
    i*size H + size H ≤ width H := by
  rw [← Nat.succ_mul,←sized H]
  exact Nat.mul_le_mul_right _ small

def assemble :=
  let d := arg.L.R
  let l := arg.R.R.R.L.L.L.minus (lit 1)
  let s := (l.quot d).times d
  arg.L.L.L.fork (s.fork d)

def seed := ((accessRoot .batch).fork (arg.L.seq pickWidth)).keep assemble

def seedCost (n : Nat) := bootSteps (logN n) n + pickCost n

theorem seedRun {q : Rect} {Q : List Rect}
    (perm : Permutation n A) (ok : Legal n q) (cl : tile (size (logN n)) q = i)
    (p : Code) :
    ∃ k F, k = knob .batch (logN n) ∧ Source (limit n) (logN n) k A F ∧
      Work ⟨limit n,[]⟩ p seed (input n A (q::Q))
        (divideArgs (logN n) k A.length F (i*size (logN n)) (depth (logN n)))
        (seedCost n) := by
  obtain ⟨k,F,t,src,boot⟩ := boot_steps .batch perm p
  let b : Budget := ⟨limit n,[]⟩
  let H := logN n
  have e := Work.same b p (input n A (q::Q))
  have u := ((e.L.fork e.R.L).use boot).fork (e.L.use (pick rfl p))
  have w := Work.same b p (.pair (.pair (divideArgs H k A.length F 0 H) (.num (size H))) (input n A (q::Q)))
  have le : q.l ≤ n := Nat.le_trans ok.2.1 ok.2.2.1
  have hp : 1 ≤ b.cap := by unfold b limit; simp; omega
  have d := w.L.R
  have x := (w.R.R.R.L.L.L.minus (Work.lit hp)).quot d
  have y := (x.out (congrArg V.num cl)).times d
    (Nat.le_trans (part_bounds ok cl).2.1 (by change q.l-1 ≤ limit n; unfold limit; omega))
  exact ⟨k,F,t,src,u.keep (w.L.L.L.fork (y.fork d))⟩

/-- The additional cut at the slab's right edge. -/
def edge (n s h : Nat) := min (s+width h) n

def extendRight : Code :=
  let sh := arg.L.L.L.L
  let n := arg.L.L.L.R
  let array := arg.L.L.R
  let N := sh.R.L
  let s := arg.R.L
  let X := (s.plus arg.R.R).minimum n
  let left := (sh.fork (N.fork ((lit 0).fork array))).fork (s.fork X)
  let rev := (sh.fork (N.fork (n.fork array))).fork
    ((n.minus n).fork (n.minus X))
  (arg.L.R.R.fork (N.fork (arg.L.R.L.fork rev))).fork left

theorem extendRun (src : Source b.cap H k A F) (top : s+width h ≤ width H) (p : Code) :
    Wire b p extendRight (divideArgs H k A.length F s h)
      (cutData H k A F s (edge A.length s h) A.length) := by
  have w := Work.same b p (divideArgs H k A.length F s h)
  have sh := w.L.L.L.L
  have n := w.L.L.L.R
  have a := w.L.L.R
  have N := sh.R.L
  have cut := (w.R.L.plus w.R.R (Nat.le_trans top (src.room (b := b)))).minimum n
  have left := (sh.fork (N.fork (Work.zero.fork a))).fork (w.R.L.fork cut)
  have rev := (sh.fork (N.fork (n.fork a))).fork ((n.minus n).fork (n.minus cut))
  exact (w.L.R.R.fork (N.fork (w.L.R.L.fork rev))).fork left

def lineCost (H : Nat) (k : Gear) (n h : Nat) := width h * perIndex H k + histCost H n

theorem lineRun (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (lo : s ≤ A.length) (p : Code) :
    Work b p (extendRight.seq primeCode) (divideArgs H k A.length F s h)
      (.num 0) (lineCost H k A.length h) := by
  have a : s ≤ edge A.length s h := by unfold edge; omega
  have b : edge A.length s h ≤ A.length := Nat.min_le_right ..
  have u := src.prep_sides a b (Nat.le_refl _) (by unfold edge; omega : edge A.length s h - s ≤ width h)
    (Nat.sub_le _ _) p
  refine (extendRun src top p).use (u.weaken ?_)
  have h := prime_level H k h
  unfold primeCost at h
  unfold lineCost
  omega

end RangeLIS.Slab

/-!
One cold worker. A width request takes no rectangles. Every other call covers one slab.
-/

namespace RangeLIS.Slab
open Code

variable {b : Budget} {H h n i s : Nat} {A : List Nat} {p : Code} {k : Gear} {F : V}
  {q : Rect} {Q : List Rect}

def prime := initCode.fork (extendRight.seq primeCode)

def readyCost (H : Nat) (k : Gear) (n h : Nat) :=
  forestCost H k h + lineCost H k n h

theorem readyRun (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (lo : s ≤ A.length) (p : Code) :
    Work b p prime (divideArgs H k A.length F s h)
      (.pair (.num 0) (.num 0)) (readyCost H k A.length h) :=
  (init_work src top p).fork (lineRun src top lo p)

structure Ready (b : Budget) (H : Nat) (k : Gear) (A : List Nat) (F : V) (s h : Nat) : Prop where
  src : Source b.cap H k A F
  top : s+width h ≤ width H
  localCuts : Cached b arg initCode (divideArgs H k A.length F s h)
  extra : Primed b H k A F s (edge A.length s h) A.length

theorem prepared (src : Source b.cap H k A F) (top : s+width h ≤ width H)
    (lo : s ≤ A.length) (hot : Cached b p prime (divideArgs H k A.length F s h)) :
    Ready b H k A F s h :=
  ⟨src,top,hot.fork.1.frame _,src.primed (by unfold edge; omega) (Nat.min_le_right ..)
    (Nat.le_refl _) (hot.fork.2.after (extendRun src top p))⟩

def pickSide : Code :=
  let r := arg.R.L.R
  let stop := arg.L.R.L.plus arg.L.R.R
  .test (r.less stop) locateCode (((arg.L.seq extendRight).fork arg.R).seq boxCode)

theorem Ready.one {l r a c : Nat} (z : Ready b H k A F s h)
    (lo : s ≤ l) (hi : l < s+width h) (lr : l < r) (rr : r ≤ A.length)
    (ac : a < c) (high : c ≤ width H) (p : Code) :
    Work b p pickSide (.pair (divideArgs H k A.length F s h) (bounds l r a c))
      (.num (box A l r a c)) (perAsk H k) := by
  have e := Work.same b p (.pair (divideArgs H k A.length F s h) (bounds l r a c))
  have stop := e.L.R.L.plus e.L.R.R (Nat.le_trans z.top (z.src.room (b := b)))
  rcases Nat.lt_or_ge r (s+width h) with lt|le
  · have hH : h ≤ H := by
      have pos : 1 < 2 := by decide
      exact Nat.le_of_not_lt fun h' => Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left _ _) z.top)
        (Nat.pow_lt_pow_right pos h')
    have w := locate_work z.src z.top z.localCuts lo (Nat.le_of_lt lt) lr rr ac high p
    exact e.R.L.R.lt stop lt (w.weaken (by unfold perAsk locateSteps; omega))
  · have w := at_cut_bound z.src z.extra lo (by unfold edge; omega) (by unfold edge; omega)
      rr (Nat.le_refl _) ac high p
    have g := ((e.L.use (extendRun z.src z.top p)).fork e.R).use w
    exact e.R.L.R.ge stop le (g.weaken (by unfold perAsk locateSteps; omega))

def queueBody : Code :=
  let q := arg.R.L
  let xs := (q.L.L.minus (lit 1)).fork q.L.R
  let ys := (q.R.L.minus (lit 1)).fork q.R.R
  let lead := (arg.L.fork (xs.fork ys)).seq pickSide
  let tail := (arg.L.fork arg.R.R).seq .again
  .test arg.R.tag (lead.fork tail) (lit 0)

def Within (s h : Nat) (q : Rect) := s ≤ q.l-1 ∧ q.l-1 < s+width h

theorem Ready.queue (z : Ready b H k A F s h)
    (ok : ∀ q ∈ Q, Legal A.length q ∧ Within s h q) (p : Code) :
    Work b p (.fn queueBody) (.pair (divideArgs H k A.length F s h) (packQ Q))
      (pack (Q.map (lenFor A))) (manyCost H k Q.length) := by
  induction Q with
  | nil =>
    have e := Work.same b queueBody (.pair (divideArgs H k A.length F s h) (packQ []))
    rw [List.length_nil,manyCost,Nat.zero_mul]
    exact Work.enter (e.R.atom Work.zero)
  | cons q Q ih =>
    obtain ⟨⟨l,lr,r,a,ac,c⟩,lo,hi⟩ := ok q (List.mem_cons_self ..)
    have pos : 1 ≤ b.cap := Nat.le_trans (by decide : 1 ≤ 2) (z.src.two (b := b))
    have e := Work.same b queueBody (.pair (divideArgs H k A.length F s h) (packQ (q::Q)))
    have w := e.R.L
    have xs := (w.L.L.minus (Work.lit pos)).fork w.L.R
    have ys := (w.R.L.minus (Work.lit pos)).fork w.R.R
    have ans := z.one lo hi (by omega : q.l-1 < q.r) r (by omega : q.a-1 < q.b)
      (Nat.le_trans c z.src.order) queueBody
    have y := ih (fun t ht => ok _ (List.mem_cons_of_mem _ ht))
    have head := (e.L.fork (xs.fork ys)).use ans
    have tail := (e.L.fork e.R.R).use y.again
    rw [List.length_cons,manyCost,Nat.succ_mul]
    exact Work.weaken (Work.enter (e.R.node (head.fork tail))) (by unfold manyCost; omega)

def handle := (arg.L.seq prime).keep ((arg.R.L.fork arg.R.R.R.R).seq (.fn queueBody))
def worker : Code := .test arg.R.R.tag (seed.keep handle) ((arg.L.seq pickWidth).fork (lit 0))

def allocation (n m : Nat) :=
  let H := logN n
  let k := knob .batch H
  pickCost n + seedCost n + (readyCost H k n (depth H) + manyCost H k m)

def answers (n : Nat) (A : List Nat) : List Rect → List Nat
  | [] => [size (logN n)]
  | q::Q => (q::Q).map (lenFor A)

theorem workerRun (perm : Permutation n A) (ok : ∀ q ∈ Q, Legal n q)
    (bin : ∀ q ∈ Q, tile (size (logN n)) q = i) :
    Work ⟨limit n,[]⟩ worker worker (input n A Q)
      (pack (answers n A Q)) (allocation n Q.length) := by
  have e := Work.same ⟨limit n,[]⟩ worker (input n A Q)
  cases Q with
  | nil =>
    have a := (e.L.use (pick rfl worker)).fork Work.zero
    refine e.R.R.atom (a.weaken ?_)
    dsimp only [allocation]
    omega
  | cons q Q =>
    have leg := ok q (List.mem_cons_self ..)
    have key := bin q (List.mem_cons_self ..)
    obtain ⟨k,F,t,src,init⟩ := seedRun (Q := Q) perm leg key worker
    let H := logN n
    let s := i*size H
    let h := depth H
    let Z := divideArgs H k A.length F s h
    let data := input n A (q::Q)
    obtain ⟨small,lo,hi⟩ := part_bounds leg key
    have top := inside small
    have low : s ≤ A.length := Nat.le_trans lo (by rw [perm.size]; have := leg.2.1; have := leg.2.2.1; omega)
    have ready := readyRun (b := ⟨limit n,[]⟩) src top low worker
    obtain ⟨K,len,hot⟩ := ready.share
    rw [List.append_nil] at hot
    let b : Budget := ⟨limit n,K⟩
    have warmed := prepared (b := b) src top low hot.cached
    have good : ∀ v ∈ q::Q, Legal A.length v ∧ Within s h v := by
      intro v hv
      exact ⟨perm.size.symm ▸ ok v hv,(part_bounds (ok v hv) (bin v hv)).2⟩
    have loop := warmed.queue good worker
    have w := Work.same b worker (.pair Z data)
    have a := Work.same b worker (.pair (.pair (.num 0) (.num 0)) (.pair Z data))
    have dec := (w.L.use hot).keep ((a.R.L.fork a.R.R.R.R).use loop)
    have fin := Work.pay (b := ⟨limit n,[]⟩) K (dec.change rfl (by simp [b]))
    refine e.R.R.node ((init.keep fin).weaken ?_)
    dsimp only [allocation]
    rw [perm.size] at len
    rw [←t]
    omega

theorem workerExecution (perm : Permutation n A) (ok : ∀ q ∈ Q, Legal n q)
    (bin : ∀ q ∈ Q, tile (size (logN n)) q = i) :
    ∃ m t, Run (limit n) worker worker (input n A Q) blank (pack (answers n A Q)) m t ∧
      t ≤ (allocation n Q.length+1)*worker.nodes :=
  (workerRun perm ok bin).cold

end RangeLIS.Slab

/-!
Sharper charges for the full right history and the shorter guide inventory.
-/

namespace RangeLIS.Slab
open Code

variable {n m H h d t v : Nat}

def shortFactor (n : Nat) := (logN n+2)^3

theorem cube_pos (n : Nat) : 0 < shortFactor n := Nat.pow_pos (by omega)

theorem cube_low (n : Nat) : shortFactor n ≤ setupFactor .batch n := by
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 8))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))

theorem count_price (n : Nat) :
    count (logN n) * shortFactor n ≤ 64 * setupFactor .batch n := by
  let H := logN n
  let s := Nat.sqrt (2*H)
  have a : H-depth H ≤ s+1+5*logN H := by simp only [s,depth,target]; omega
  have le := width_mono a
  have l : 2^(logN H) ≤ 2*(H+2) := Nat.le_trans (log_small H) (by omega)
  unfold width at le
  rw [Nat.pow_add, Nat.pow_succ,Nat.mul_comm 5,Nat.pow_mul] at le
  have big := Nat.le_trans le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 5))
  apply Nat.le_trans (Nat.mul_le_mul_right (shortFactor n) big)
  change (2^s*2*(2*(H+2))^5)*(H+2)^3 ≤ 64*((H+2)^8*2^s)
  apply Nat.le_of_eq
  rw [Nat.mul_pow,show 64 = 2*2^5 by decide,show 8 = 5+3 by decide,Nat.pow_add]
  ac_rfl

theorem size_price (n : Nat) :
    size (logN n)*setupFactor .batch n ≤ 2^66*(n+1)*shortFactor n := by
  let H := logN n
  let s := Nat.sqrt (2*H)
  by_cases split : depth H ≤ 2
  · have x : size H ≤ 4 := width_mono split
    have y := CPU.uniform_factor .batch n
    apply Nat.le_trans (Nat.mul_le_mul x y)
    have z : 4 * (2^64 * (n+1)) = 2^66*(n+1) := by rw [← Nat.mul_assoc]
    rw [z]
    exact Nat.le_mul_of_pos_right _ (cube_pos n)
  · have a : depth H + (s+5*logN H) ≤ H := by simp only [s,depth,target] at *; omega
    have l : H+2 ≤ 2^(logN H) := log_cover H
    have p : size H * ((H+2)^5 * 2^s) ≤ width H := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 5)))
      rw [Nat.mul_comm _ (2^s),←Nat.pow_mul,Nat.mul_comm (logN H) 5,←Nat.pow_add]
      unfold size width
      rw [←Nat.pow_add]
      exact width_mono a
    have j : width H ≤ 2^66*(n+1) := Nat.le_trans (log_small n)
      (Nat.mul_le_mul_right _ (by decide))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans p j))
    change size H*((H+2)^8*2^s) ≤ size H*((H+2)^5*2^s)*(H+2)^3
    apply Nat.le_of_eq
    rw [show 8 = 5+3 by decide,Nat.pow_add]
    ac_rfl

theorem initial (n : Nat) :
    pickCost n + seedCost n ≤ 100*((n+1)*logarithmSquare (logN n)) := by
  have l := logarithm_bound (logN n)
  have t := Nat.mul_le_mul_left (n+1) l
  rw [Nat.succ_mul] at t
  have r : logarithmSquare (logN n) ≤ (n+1)*logarithmSquare (logN n) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold seedCost pickCost bootSteps tuneCost bufferCost
  omega

theorem tail_price (n H : Nat) : histCost H n ≤ 3*((n+1)*logarithmSquare H) := by
  have := search_square H
  have more : 2*(H+2) ≤ logarithmSquare H := Nat.mul_le_mul_right _ (by omega : 2 ≤ H+2)
  have h : histUnit H ≤ 3*logarithmSquare H := by unfold histUnit addCost; omega
  apply Nat.le_trans (Nat.mul_le_mul_left (n+1) h)
  exact Nat.le_of_eq (by ac_rfl)

theorem in_slab (k : Gear) (top : h ≤ H) (lim : m ≤ width h) :
    readyCost H k n h + manyCost H k m + 1 ≤
      histCost H n + 600 * (width h * scaleRate H k) := by
  have p := Nat.le_trans (ask_total H k) (Nat.mul_le_mul_left _ (query_lower H k).2)
  have q := Nat.mul_le_mul lim (Nat.le_trans p (Nat.mul_le_mul_left _ (rate_long H k).2.1))
  rw [Nat.mul_left_comm] at q
  have a : 0 < width h * scaleRate H k :=
    Nat.mul_pos (width_pos _) (Nat.lt_of_lt_of_le (by omega : 0 < H+2)
      (Nat.le_trans (rate_long H k).1 (rate_long H k).2.1))
  have g := Nat.mul_le_mul (show (h+1)+1 ≤ H+2 by omega)
    (Nat.mul_le_mul_left (width h) (index_total H k))
  rw [Nat.succ_mul (h+1),Nat.mul_left_comm (width h) 500,
    Nat.mul_left_comm (H+2) 500,Nat.mul_left_comm (H+2) (width h)] at g
  unfold readyCost lineCost forestCost manyCost
  unfold scaleRate at a q ⊢
  omega

theorem raw (small : m ≤ size (logN n)) :
    allocation n m + 1 ≤ 110*((n+1)*logarithmSquare (logN n)) +
      600 * (size (logN n) * scaleRate (logN n) (knob .batch (logN n))) := by
  have a := initial n
  have c := in_slab (n := n) (knob .batch (logN n)) (depth_le _) small
  have e := tail_price n (logN n)
  dsimp only [allocation]
  unfold size
  omega

def priceConstant (v : Nat) := 40 + (220 + 600*1024*2^66)*v

theorem low_charge (n : Nat) :
    (n+1)*logarithmSquare (logN n)*logN n * fanout .batch n ≤ 2*((n+1)*shortFactor n) := by
  let H := logN n
  have h := Nat.mul_le_mul_left ((n+1)*logarithmSquare H) (by omega : H ≤ H+2)
  apply Nat.le_trans (Nat.mul_le_mul_right 2 h)
  change (n+1)*((H+2)*(H+2))*(H+2)*2 ≤ 2*((n+1)*(H+2)^3)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_of_eq (by ac_rfl)

theorem local_charge (n : Nat) :
    size (logN n) * scaleRate (logN n) (knob .batch (logN n)) * logN n * fanout .batch n ≤
      1024*2^66*((n+1)*shortFactor n) := by
  rw [Nat.mul_assoc (size _) _ (logN n), Nat.mul_assoc (size _)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (scale_charge (mode := .batch) rfl))
  rw [Nat.mul_left_comm, Nat.mul_assoc]
  have := size_price n
  rw [Nat.mul_assoc (2^66)] at this
  exact Nat.mul_le_mul_left _ this

theorem pay (small : m ≤ size (logN n)) (cost : t ≤ (allocation n m+1)*v) :
    charge n t * fanout .batch n ≤ priceConstant v * (n+1)*shortFactor n := by
  let H := logN n
  let X := (n+1)*logarithmSquare H
  let R := size H * scaleRate H (knob .batch H)
  let W := (n+1)*shortFactor n
  let B := fanout .batch n
  have a : 0 < logarithmSquare H := Nat.mul_pos (by omega) (by omega)
  have base : n+1 ≤ X := Nat.le_mul_of_pos_right _ a
  have b : 20*(n+1)+t ≤ 20*X + (110*X+600*R)*v :=
    Nat.add_le_add (Nat.mul_le_mul_left 20 base) (Nat.le_trans cost (Nat.mul_le_mul_right _ (raw small)))
  apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right H b))
  have eq : (20*X+(110*X+600*R)*v)*H*B =
      20*(X*H*B) + (110*(X*H*B) + 600*(R*H*B))*v := by
    simp only [Nat.add_mul,Nat.mul_assoc]
    rw [Nat.mul_left_comm v H B]
    ac_rfl
  rw [eq]
  have lo : X*H*B ≤ 2*W := low_charge n
  have hi : R*H*B ≤ 1024*2^66*W := local_charge n
  have t := Nat.add_le_add (Nat.mul_le_mul_left 20 lo)
    (Nat.mul_le_mul_right v (Nat.add_le_add (Nat.mul_le_mul_left 110 lo) (Nat.mul_le_mul_left 600 hi)))
  apply Nat.le_trans t
  rw [Nat.mul_assoc (priceConstant v)]
  change _ ≤ priceConstant v * W
  unfold priceConstant
  rw [Nat.add_mul 40 _ W, Nat.mul_right_comm _ v W,Nat.add_mul 220 _ W,
    ← Nat.mul_assoc 20 2,← Nat.mul_assoc 110 2,← Nat.mul_assoc 600,
    ← Nat.mul_assoc 600 1024]
  exact Nat.le_refl _

end RangeLIS.Slab
