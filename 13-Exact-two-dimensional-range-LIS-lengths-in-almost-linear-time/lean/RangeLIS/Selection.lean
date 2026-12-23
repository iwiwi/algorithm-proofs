module

public import RangeLIS.Catalog

@[expose] public section

/-!
Recover an attaining split. Only a strict improvement over both end caps needs a race site.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

variable {w u : List Nat} {N a c s l i y k : Nat} {g : Curve}

theorem positiveRight (best : Best a c (reward N (env w s l) g) k)
    (up : Up g) (lt : env w s l c < k) : 0 < g (N-a) := by
  obtain ⟨j,aj,jc,e⟩ := best.1
  have := up (N-j) (N-a) (by omega)
  have := env_up w s l j c jc
  unfold reward at e
  omega

theorem crownAttains (floor : a ≤ s) (top : c ≤ N) (high : N-c ≤ y)
    (best : Best a c (reward N (env w s l) g) k)
    (left : env w s l c < k) (right : g (N-a) < k) (up : Up g)
    (same : ∀ j, j ≤ N → g j = score u y j)
    (win : Wins (priority N (env w s l) (padded u y)) 0 N i) :
    a ≤ i+1 ∧ i+1 ≤ c ∧ reward N (env w s l) g (i+1) = k := by
  obtain ⟨⟨t,at',tc,e⟩,limit⟩ := best
  unfold reward at e
  have leftAt := env_up w s l t c tc
  have rightAt := up (N-t) (N-a) (by omega)
  have active : y < N-t := by
    apply Nat.lt_of_not_le
    intro le
    rw [same _ (by omega),cap_zero _ le] at e
    omega
  obtain ⟨j,jt,jump,level⟩ := earlier_jump (env_up w s l) (env_zero w s l)
    (by omega : 0 < env w s l t)
  have prev := win.best j ⟨Nat.zero_le _,by omega⟩
  have comp := up (N-t) (N-(j+1)) (by omega)
  rw [same (N-(j+1)) (by omega)] at comp
  have atJ : priority N (env w s l) (padded u y) j =
      env w s l t + N + (y + score u y (N-(j+1))) := by
    rw [priority,reward,ranked,ite_eq_left jump,level,show N-1-j=N-(j+1) by omega,
      padded_high u (by omega : y ≤ N-(j+1))]
  have big : k+N+y ≤ priority N (env w s l) (padded u y) i := by
    rw [atJ] at prev; omega
  rw [priority,reward,ranked,show N-1-i=N-(i+1) by omega] at big
  have inN := win.mem.2
  have bound := padded_le u y (N-(i+1))
  have lo : a ≤ i+1 := by
    apply Nat.le_of_not_lt
    intro h
    rw [env_flat w (by omega : i+1 ≤ s),ite_eq_right (Nat.not_lt_zero _)] at big
    omega
  have hi : i+1 ≤ c := by
    apply Nat.le_of_not_lt
    intro h
    have := env_slope w s l (Nat.le_of_lt h)
    split at big <;> omega
  have reach : y ≤ N-(i+1) := by
    have := env_up w s l _ _ hi
    split at big <;> omega
  refine ⟨lo,hi,Nat.le_antisymm (limit _ lo hi) ?_⟩
  rw [reward,same _ (by omega)]
  rw [padded_high u reach] at big
  split at big <;> omega

/-- Return a legal cap, with the score supplied by the length solver. -/
def chooseRace : Code :=
  let data := arg.R
  let key := data.R.R.R
  let N := key.L.L.R.L.L
  let a := key.R.L.L
  let recover := data.L
  let left := key.R.R
  let raceData := key.L.fork (recover.L.fork (left.fork recover.R.R))
  let root := (N.fork (lit 0)).fork left
  let win := ((raceData.fork root).seq race).plus (lit 1)
  .test (arg.L.less data.R.L) win a

def chooseRight :=
  let key := arg.R.R.R
  let size := key.L.L.R.L
  let a := key.R.L.L
  let value := ((size.fork arg.L.R.R).fork (size.L.minus a)).seq fastRead
  (value.minus arg.L.R.L).keep chooseRace

def chooseSide : Code :=
  let data := arg.R
  let key := data.R.R
  let root := key.L.L.R
  let restore := (root.R.R.fork data.R.L).seq recover
  .test (arg.L.less data.L) ((restore.fork data).seq chooseRight) key.R.L.R

def chooseCap : Code :=
  let root := arg.R.R.L.L.R
  let left := ((root.L.fork arg.R.R.R.R).fork arg.R.R.R.L.R).seq fastRead
  left.keep chooseSide

def capTime (H : Nat) (t : Tuning) :=
  levelCount H t.u + (levelCount H t.u + raceTime H t (level t.k H+1))

def trial (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (a c : Nat) (f g : Curve) :=
  V.pair (surface H g) (pairKey H t S v T ys a c f)

variable {b : Budget} {H x p q r : Nat} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H}

section
variable (h : Matchup b H t S v T fs rs gs zs ys w x a c)
include h

theorem rightRun (floor : a ≤ s) (left : Holds H fs (env w s l)) (high : width H-c ≤ y)
    (ry : y < width H) (rx : r ≤ x)
    (same : ∀ i, i ≤ width H → env (S.row x) p q i = score (S.row r) y i)
    (right : Holds H zs (S.right r y))
    (best : Best a c (reward (width H) (env w s l) (env (S.row x) p q)) k)
    (lt : env w s l c < k) (o : Code) :
    ∃ i, a ≤ i ∧ i ≤ c ∧ reward (width H) (env w s l) (env (S.row x) p q) i = k ∧
      Work b o chooseRight (.pair (recovered H S r y) (.pair (.num k)
        (trial H t S v T ys a c (env w s l) (env (S.row x) p q)))) (.num i)
        (levelCount H t.u + raceTime H t (level t.k H+1)) := by
  let f := env w s l
  let g := env (S.row x) p q
  let datum := V.pair (recovered H S r y) (.pair (.num k) (trial H t S v T ys a c f g))
  have rich : Race b H t S v T fs rs gs zs ys f r y :=
    ⟨h.ok,h.group,h.pos,h.base,h.stock,env_up w s l,env_size h.size _ _,
      Nat.lt_of_le_of_lt rx h.row,Nat.le_of_lt ry,left,right⟩
  have up := env_up (S.row x) p q
  have pos := positiveRight best up lt
  have ac := Nat.le_of_lt h.range
  have active : y < width H-a := by
    apply Nat.lt_of_not_le
    intro le
    rw [same _ (Nat.sub_le ..),cap_zero _ le] at pos
    omega
  have e := Work.same b o datum
  have key := e.R.R.R
  have size := key.L.L.R.L
  have rightRead := ((size.fork e.L.R.R).fork (size.L.minus key.R.L.L)).use
    (rich.readRight (Nat.sub_le _ a) o)
  have val : S.right r y (width H-a) - y = g (width H-a) := by
    unfold Strip.right g
    rw [padded_high _ (Nat.le_of_lt active),same _ (Nat.sub_le ..),Nat.add_sub_cancel_left]
  have base := (rightRead.subtract e.L.R.L).out (congrArg V.num val)
  have z := Work.same b o (.pair (.num (g (width H-a))) datum)
  have data := z.R
  have info := data.R.R.R
  by_cases strict : g (width H-a) < k
  · let i := crown S H f r y 0 H
    have win : Wins (priority (width H) f (S.right r y)) 0 (width H) i := by
      have w := crownWins S H f r y 0 H
      rw [Nat.zero_add] at w
      exact w
    obtain ⟨lo,hi,eq⟩ := crownAttains floor h.limit high best lt strict up same win
    have call := rich.run (d := H) (env_zero ..) (zero_aligned _)
      (by rw [Nat.zero_add]; exact Nat.le_refl _) (fun _ => Nat.le_refl _) o
    have rd := info.L.fork (data.L.L.fork (info.R.R.fork data.L.R.R))
    have root := (info.L.L.R.L.L.fork Work.zero).fork info.R.R
    have plus := ((rd.fork root).use call).sum
      (Work.lit (Nat.le_trans (by decide : 1 ≤ 2) h.base.hp))
      (Nat.le_trans win.mem.2 h.capacity)
    exact ⟨_,lo,hi,eq,base.keep (z.L.lt data.R.L strict plus)⟩
  have lower := best.2 a (Nat.le_refl _) ac
  rw [reward,env_flat w floor,Nat.zero_add] at lower
  have eq : reward (width H) (env w s l) g a = k := by
    rw [reward,env_flat w floor,Nat.zero_add]
    exact Nat.le_antisymm lower (Nat.le_of_not_lt strict)
  exact ⟨a,Nat.le_refl _,ac,eq,base.keep
    (z.L.ge data.R.L (Nat.le_of_not_lt strict) (info.R.L.L.weaken (Nat.zero_le _)))⟩

end

section
variable (h : Matchup b H t S v T fs rs gs zs ys w x a c)
include h

theorem capRun (floor : a ≤ s) (left : Holds H fs (env w s l)) (high : width H-c ≤ p)
    (band : Holds H rs (env (S.row x) p q))
    (best : Best a c (reward (width H) (env w s l) (env (S.row x) p q)) k) (o : Code) :
    ∃ i, a ≤ i ∧ i ≤ c ∧ reward (width H) (env w s l) (env (S.row x) p q) i = k ∧
      Work b o chooseCap (.pair (.num k)
        (trial H t S v T ys a c (env w s l) (env (S.row x) p q))) (.num i) (capTime H t) := by
  let f := env w s l
  let g := env (S.row x) p q
  let datum := V.pair (.num k) (trial H t S v T ys a c f g)
  have hot : Routed b H t.u f := by
    obtain ⟨r,m,eq⟩ := left
    exact (h.stock.supply.read _ ⟨r,List.mem_append.mpr (.inl m),eq⟩).1
  have run := fastReadRun h.base.hp h.capacity h.pos hot (env_up _ _ _)
    (Nat.le_trans (env_size h.size s l) h.capacity) h.limit o
  rw [show f 0 = 0 from env_zero ..,Nat.sub_zero] at run
  have e := Work.same b o datum
  have x' := ((e.R.R.L.L.R.L.fork e.R.R.R.R).fork e.R.R.R.L.R).use run
  have z := Work.same b o (.pair (.num (f c)) datum)
  have d := z.R
  by_cases lt : f c < k
  · have up := env_up (S.row x) p q
    have positive := Nat.lt_of_lt_of_le (positiveRight best up lt) (up _ _ (Nat.sub_le ..))
    obtain ⟨r,y,fy,ry,rx,same,right,pre⟩ := h.stock.bands.realize h.base h.shape h.row positive band
    have recov := (d.R.R.L.L.R.R.R.fork d.R.L).use (pre o)
    obtain ⟨i,lo,hi,eq,call⟩ := rightRun h floor left (Nat.le_trans high fy) ry rx same right best lt o
    refine ⟨_,lo,hi,eq,?_⟩
    exact x'.keep (z.L.lt d.L lt ((recov.fork d).use call))
  have ac := Nat.le_of_lt h.range
  have lower := best.2 c ac (Nat.le_refl _)
  rw [reward,env_flat _ high,Nat.add_zero] at lower
  have eq : reward (width H) f g c = k := by
    unfold g
    rw [reward,env_flat _ high,Nat.add_zero]
    exact Nat.le_antisymm lower (Nat.le_of_not_lt lt)
  refine ⟨c,ac,Nat.le_refl _,eq,?_⟩
  exact x'.keep (z.L.ge d.L (Nat.le_of_not_lt lt) (d.R.R.R.L.R.weaken (Nat.zero_le _)))

end

end RangeLIS.Report

/-!
Read both witness strings at the chosen caps and retain them through maxima.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def ticket (k : Nat) (x y : V) := V.pair (.num k) (.pair x y)

def Attains (N a c : Nat) (w r : List Nat) (k : Nat) (v : V) :=
  ∃ x y i, v = ticket k x y ∧ a ≤ i ∧ i ≤ c ∧ Trim x ∧ Trim y ∧
    Chain w a i (letters x) ∧ Chain r (N-c) (N-i) (letters y) ∧
    (letters x).length + (letters y).length = k

def ticketInput (H : Nat) (t : Tuning) (S : Strip) (v T : V) (ys : Archive H)
    (a c : Nat) (left right : V) :=
  V.pair right (.pair (Blocks.board H t S v T ys) (.pair (.pair (.num a) (.num c)) left))

def play : Code :=
  let ordinary := arg.L.L.fork (arg.R.L.fork (arg.R.R.L.fork arg.R.R.R.L))
  let select := (ordinary.seq (bandPair.keep (arg.L.fork (arg.seq chooseCap))))
  let size := arg.R.R.L.L.R.L
  let one := (arg.R.R.R.R.fork size).fork arg.L.R
  let two := (arg.R.L.fork size).fork (size.L.minus arg.L.R)
  select.keep (arg.L.L.fork ((one.seq showChain).fork (two.seq showChain)))

def playTime (H : Nat) (t : Tuning) :=
  pairTime H t + capTime H t + (levelCount H t.u + levelCount H t.u)

variable {H x a c s l p q : Nat} {b : Budget} {t : Tuning} {S : Strip} {v T : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {w : List Nat}

theorem playRun {left right : V}
    (h : Matchup b H t S v T fs rs gs zs ys w x a c)
    (floor : a ≤ s) (high : width H-c ≤ p)
    (hl : Holds H fs (env w s l)) (hr : Holds H rs (env (S.row x) p q))
    (first : Exhibits True b H t.u w s (env w s l) left)
    (second : Exhibits True b H t.u (S.row x) p (env (S.row x) p q) right) (o : Code) :
    ∃ k z, Best a c (reward (width H) (env w s l) (env (S.row x) p q)) k ∧
      Attains (width H) a c w (S.row x) k z ∧
      Work b o play (ticketInput H t S v T ys a c left right) z (playTime H t) := by
  let f := env w s l
  let g := env (S.row x) p q
  let datum := ticketInput H t S v T ys a c left right
  obtain ⟨k,best,r⟩ := h.pair floor hl high hr o
  obtain ⟨i,lo,hi,eq,cap⟩ := capRun h floor hl high hr best o
  have bound := Nat.le_trans hi h.limit
  obtain ⟨z,hz,nz,ez,wr⟩ := Exhibits.show h.base.hp h.capacity h.pos
    (first.transfer (List.Sublist.refl _) floor) (env_zero ..) bound o
  obtain ⟨y,hy,ny,ey,wq⟩ := Exhibits.show h.base.hp h.capacity h.pos
    (second.transfer (List.Sublist.refl _) high) (env_zero ..) (Nat.sub_le (width H) i) o
  have e := Work.same b o datum
  have plain := (e.L.L.out second.head).fork
    (e.R.L.fork (e.R.R.L.fork (e.R.R.R.L.out first.head)))
  have j := Work.same b o (.pair (.num k) (trial H t S v T ys a c f g))
  have enter := plain.use (r.keep (j.L.fork (j.use cap)))
  have d := Work.same b o (.pair (.pair (.num k) (.num i)) datum)
  have size := d.R.R.L.L.R.L
  have one := ((d.R.R.R.R.fork size).fork d.L.R).use wr
  have two := ((d.R.L.fork size).fork (size.L.minus d.L.R)).use wq
  refine ⟨k,ticket k z y,best,⟨z,y,i,rfl,lo,hi,hz,hy,nz,ny,by rw [ez,ey]; exact eq⟩,?_⟩
  exact (enter.keep (d.L.L.fork (one.fork two))).weaken (by unfold playTime; omega)

def better : Code := .test (arg.L.L.less arg.R.L) arg.R arg.L

theorem retain {N a c k j : Nat} {w r : List Nat} {x y : V}
    (l : Attains N a c w r k x) (g : Attains N a c w r j y) (b : Budget) (p : Code) :
    ∃ z, Attains N a c w r (max k j) z ∧ Wire b p better (.pair x y) z := by
  have h := l
  have h' := g
  obtain ⟨x₀,x₁,_,rfl,_⟩ := l
  obtain ⟨y₀,y₁,_,rfl,_⟩ := g
  have e := Work.same b p (.pair (ticket k x₀ x₁) (ticket j y₀ y₁))
  by_cases lt : k < j
  · rw [Nat.max_eq_right (Nat.le_of_lt lt)]
    exact ⟨_,h',e.L.L.lt e.R.L lt e.R⟩
  · have ge := Nat.le_of_not_lt lt
    rw [Nat.max_eq_left ge]
    exact ⟨_,h,e.L.L.ge e.R.L ge e.L⟩

def path (H u : Nat) (z v : V) (s d a : Nat) (ctx : V) :=
  V.pair v (.pair (.pair (.num (a-s)) (.num (width d))) (.pair (kit H u z) ctx))

def chooseGroup : Code :=
  let off := arg.R.L.L
  let n := arg.R.L.R
  let cfg := arg.R.R.L
  let m := digitStep n cfg.L.R
  let i := prefixCode off m
  let band := ((arg.L.fork cfg).fork ((n.fork m).fork i)).seq showBand
  band.L.fork (band.R.fork (((off.minus i).fork m).fork arg.R.R))

def selectBody (one : Code) : Code :=
  let run := (arg.L.fork arg.R.R.R.R).seq one
  let both := ((arg.R.seq .again).fork run).seq better
  chooseGroup.seq (.test moreGroups both run)

def select (one : Code) := Code.fn (selectBody one)

section
variable {u d : Nat} {z ctx : V} {one : Code}

theorem groupsTest (unit : 1 ≤ b.cap) (H u s d a : Nat) (z v e ctx : V) (p : Code) :
    Tests b p moreGroups (.pair e (path H u z v s (d-u) a ctx)) (u < d) 0 := by
  have e' := Work.same b p (.pair e (path H u z v s (d-u) a ctx))
  obtain ⟨j,lt,q⟩ := (Work.lit unit).testLT e'.R.R.L.R
  refine ⟨j,lt.trans ?_,q⟩
  constructor
  · intro g
    by_cases le : d ≤ u
    · rw [show d-u=0 by omega,width_zero] at g
      omega
    omega
  · intro go
    exact width_mono (by omega : 1 ≤ d-u)

theorem groupRun {v : V} {d s k N e f : Nat} {r m : List Nat} {P : Curve → Nat → Prop}
    (pos : 0 < u) (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (lo : s ≤ a) (hi : a < s+width d) (dh : d ≤ H) (len : w.length ≤ b.cap)
    (zero : Blank True b H u z) (tree : Catalog True b H u z w s d v)
    (hot : Offered b H u fs w s d)
    (task : ∀ l j x, a ≤ l → Holds H fs (env w l j) →
      Exhibits True b H u w l (env w l j) x → ∀ p,
        ∃ i y, P (env w l j) i ∧ Attains N e f r m i y ∧ Work b p one (.pair x ctx) y k)
    (combine : ∀ m r i j, P (env w a m) i → P (env w m r) j → a ≤ m → m ≤ r →
      P (env w a r) (max i j)) (p : Code) :
    ∃ i y, P (env w a (s+width d)) i ∧ Attains N e f r m i y ∧
      Work b p (select one) (path H u z v s d a ctx) y (foldTime u d k) := by
  have unit : 1 ≤ b.cap := by omega
  let i := baseAt (step d u) (a-s)
  obtain ⟨al,l,right⟩ := at_bounds (step_pos d u) (a-s)
  have lt : s+i ≤ a := by unfold i; omega
  have ge : a < s+i+step d u := by unfold i; omega
  have top : i+step d u ≤ width d := al.next (end_aligned ..) (by omega)
  have known := (hot.here _ al top).1
  obtain ⟨x,h,call⟩ := tree.call two cap len zero dh al top (selectBody one)
  let v' := below d u v i
  let cur := path H u z v' (s+i) (d-u) a ctx
  have test := groupsTest unit H u (s+i) d a z v' x ctx (selectBody one)
  have w0 := Work.same b (selectBody one) (path H u z v s d a ctx)
  have part := digitRun unit w0.R.L.R w0.R.R.L.L.R
  have reach := Nat.le_trans (width_mono dh) cap
  have offset := prefixRun w0.R.L.L part (by omega : a-s ≤ b.cap)
  have input := (w0.L.fork w0.R.R.L).fork ((w0.R.L.R.fork part).fork offset)
  have jump := input.use call
  have idx := (w0.R.L.L.minus offset).out (congrArg V.num (show a-s-i=a-(s+i) by omega))
  have line : Wire b (selectBody one) chooseGroup (path H u z v s d a ctx) (.pair x cur) :=
    jump.L.fork (jump.R.fork ((idx.fork part).fork w0.R.R))
  have q := Work.same b (selectBody one) (.pair x cur)
  unfold band at known h
  rcases Nat.lt_or_ge u d with more|stop
  · obtain ⟨j,y,pj,aj,rj⟩ := groupRun (d := d-u) pos two cap lt ge (by omega) len zero
      (tree.child al top) (hot.child al top) task combine (selectBody one)
    have eq : lower s d u i = s+i+width (d-u) := by
      unfold lower Fast.skip; rw [ite_eq_right (Nat.not_le.mpr more)]; rfl
    rw [eq] at known h
    obtain ⟨j',y',pj',aj',rj'⟩ := task _ _ _ (Nat.le_of_lt ge) known h (selectBody one)
    have run := (q.L.fork q.R.R.R.R).use rj'
    obtain ⟨out,ok,r'⟩ := retain aj aj' b (selectBody one)
    have both := ((q.R.use rj.again).fork run).seq r'
    have sub := count_fewer pos more
    have last : s+i+width (d-u) ≤ s+width d := by unfold step at top; omega
    refine ⟨_,_,combine _ _ _ _ pj pj' (Nat.le_of_lt ge) last,ok,?_⟩
    exact Work.weaken (Work.enter (line.use (test.onWire more both)))
      (by unfold foldTime; rw [←sub,Nat.succ_mul (levelCount (d-u) u)]; omega)
  · have eq : lower s d u i = a := by
      have sh : step d u = 1 := by rw [step,Nat.sub_eq_zero_of_le stop,width_zero]
      unfold lower Fast.skip; rw [ite_eq_left stop]; omega
    rw [eq] at known h
    obtain ⟨j,y,pj,aj,rj⟩ := task _ _ _ (Nat.le_refl _) known h (selectBody one)
    have run := (q.L.fork q.R.R.R.R).use rj
    have cost := Nat.mul_le_mul_right (k+1) (show 1 ≤ levelCount d u from Nat.succ_pos _)
    exact ⟨_,_,pj,aj,Work.weaken (Work.enter (line.use (test.offWire (Nat.not_lt.mpr stop) run)))
      (by unfold foldTime; omega)⟩
termination_by d
decreasing_by omega

end

end RangeLIS.Report

/-!
Select among pairs of first-letter groups and preserve a witness at each maximum.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def context (H : Nat) (t : Tuning) (S : Strip) (v T : V)
    (ys : Archive H) (z R : V) (a c : Nat) :=
  V.pair (.pair (Blocks.board H t S v T ys) (.pair (.num a) (.num c)))
    (.pair R (kit H t.u z))

def selectRow := startPairs.seq (select play)
def selectAll := select selectRow

def allTime (H : Nat) (t : Tuning) :=
  foldTime t.u H (foldTime t.u H (playTime H t))

variable {H x a c l s : Nat} {b : Budget} {t : Tuning} {S : Strip} {v T z L R : V}
  {fs rs gs zs : List Curve} {ys : Archive H} {w : List Nat}

section
variable (h : Matchup b H t S v T fs rs gs zs ys w x a c)
include h

theorem selectRowRun (zero : Blank True b H t.u z)
    (hot : Offered b H t.u rs (S.row x) 0 H) (tree : Catalog True b H t.u z (S.row x) 0 H R)
    (floor : a ≤ s) (left : Holds H fs (env w s l))
    (first : Exhibits True b H t.u w s (env w s l) L) (p : Code) :
    ∃ k y, Best a c (reward (width H) (env w s l) (score (S.row x) (width H-c))) k ∧
      Attains (width H) a c w (S.row x) k y ∧
      Work b p selectRow (.pair L (context H t S v T ys z R a c)) y
        (foldTime t.u H (playTime H t)) := by
  let P := fun g => Best a c (reward (width H) (env w s l) g)
  have high : width H-c < 0+width H := by have := h.range; have := h.limit; omega
  have length : (S.row x).length ≤ b.cap :=
    Nat.le_trans (part_sub ..).length_le (Nat.le_trans h.base.size h.capacity)
  obtain ⟨k,y,best,ok,run⟩ := groupRun (P := P) (one := play)
    (ctx := .pair (Blocks.board H t S v T ys) (.pair (.pair (.num a) (.num c)) L))
    h.pos h.base.hp h.capacity (Nat.zero_le _) high (Nat.le_refl _) length zero tree hot
    (fun _ _ _ f r second => playRun h floor f left r first second)
    (fun _ _ _ _ i j => unionRight i j) p
  have valid : Bounded (width H) (S.row x) := h.base.values.part _ _
  have full : env (S.row x) (width H-c) (width H) = score (S.row x) (width H-c) :=
    funext (env_score (fun i mem => (valid i mem).2) _)
  rw [Nat.zero_add,full] at best
  have e := Work.same b p (.pair L (context H t S v T ys z R a c))
  have data := e.R.L
  have N := data.L.L.R.L.L
  have key := data.L.fork (data.R.fork e.L)
  have range := (N.minus data.R.R).fork N
  have start := e.R.R.L.fork (range.fork (e.R.R.R.fork key))
  exact ⟨_,_,best,ok,start.use run⟩

theorem selectAllRun (valid : Bounded (width H) w)
    (zero : Blank True b H t.u z)
    (left : Offered b H t.u fs w 0 H) (right : Offered b H t.u rs (S.row x) 0 H)
    (first : Catalog True b H t.u z w 0 H L) (second : Catalog True b H t.u z (S.row x) 0 H R)
    (p : Code) :
    ∃ k y, Best a c (reward (width H) (score w a) (score (S.row x) (width H-c))) k ∧
      Attains (width H) a c w (S.row x) k y ∧
      Work b p selectAll (path H t.u z L 0 H a (context H t S v T ys z R a c))
        y (allTime H t) := by
  let P := fun f => Best a c (reward (width H) f (score (S.row x) (width H-c)))
  have high : a < 0+width H := by have := h.range; have := h.limit; omega
  obtain ⟨k,y,hk,ok,run⟩ := groupRun (P := P) (one := selectRow)
    (ctx := context H t S v T ys z R a c)
    h.pos h.base.hp h.capacity (Nat.zero_le _) high (Nat.le_refl _) (Nat.le_trans h.size h.capacity)
    zero first left (fun _ _ _ f l e => selectRowRun h zero right second f l e)
    (fun _ _ _ _ i j => Best.unionEnv i j) p
  have full : env w a (width H) = score w a :=
    funext (env_score (fun i mem => (valid i mem).2) _)
  rw [Nat.zero_add,full] at hk
  exact ⟨_,_,hk,ok,run⟩

end

end RangeLIS.Report

/-!
Restore order on the right and combine both sides of a position split.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def joined (N : Nat) (x y : V) := letters x ++ reflect N (letters y)
def answer (N k : Nat) (x y : V) := V.pair (.num N) (ticket k x y)

structure Output (H : Nat) (A : List Nat) (l r a c : Nat) (x y : V) : Prop where
  first : Trim x
  second : Trim y
  valid : Chain (part A l r) a c (joined (width H) x y)
  size : (joined (width H) x y).length = box A l r a c

variable {H L X R l r a c : Nat} {t : Tuning} {b : Budget} {A : List Nat} {F : V}

theorem glue {k : Nat} {v : V} (valid : Bounded (width H) A)
    (lx : l ≤ X) (xr : X ≤ r) (rr : r ≤ A.length)
    (ac : a ≤ c) (top : c ≤ width H)
    (best : Best a c (reward (width H) (score (part A l X) a)
      (score (part (reflect (width H) A) (A.length-r) (A.length-X)) (width H-c))) k)
    (att : Attains (width H) a c (part A l X)
      (part (reflect (width H) A) (A.length-r) (A.length-X)) k v) :
    ∃ x y, Output H A l r a c x y ∧ v = ticket (box A l r a c) x y := by
  let f := score (part A l X) a
  let g := score (part (reflect (width H) A) (A.length-r) (A.length-X)) (width H-c)
  have peak : Peak f g H 0 0 a c k := by
    have f0 : f 0 = 0 := cap_zero _ (Nat.zero_le _)
    have g0 : g 0 = 0 := cap_zero _ (Nat.zero_le _)
    unfold reward at best
    simpa only [Peak,Nat.zero_add,f0,g0,Nat.add_zero] using best
  have value := (peak.toSide rfl valid xr rr (Nat.le_refl _) top).full lx xr ac
  obtain ⟨x,y,i,rfl,lo,hi,hx,hy,left,right,size⟩ := att
  have rev := right.reflect (Nat.sub_le (width H) i)
  rw [reflect_part (by omega : X ≤ A.length) rr,reflect_twice (valid.part X r),
    Nat.sub_sub_self (by omega : i ≤ width H),Nat.sub_sub_self top] at rev
  have all := left.append rev lo hi
  rw [part_split _ lx xr] at all
  refine ⟨x,y,⟨hx,hy,all,?_⟩,by rw [value]⟩
  rw [joined,List.length_append,reflect_length,size,value]

def collectSides : Code :=
  let data := arg.R.L.R
  let rect := arg.R.R
  let left := data.R
  let strip := data.L.R.R.R
  let n := strip.L.R.R.L
  let cfg := arg.L.R
  let first := ((cfg.fork left.L.R).fork (rect.L.L.fork left.R.R)).seq suffix
  let second := ((cfg.fork strip.L.R).fork ((n.minus rect.L.R).fork strip.R.R)).seq suffix
  let key := cfg.L.fork data.L.R.R
  let board := (arg.R.L.L.L.L.fork key).fork arg.L.L.R
  let ctx := (board.fork rect.R).fork (second.fork cfg)
  first.fork ((rect.R.L.fork cfg.L.L).fork (cfg.fork ctx))

def consult : Code :=
  let saved := (arg.L.seq install).fork (arg.L.R.seq illustrate)
  saved.keep (arg.L.R.L.L.fork (collectSides.seq selectAll))

theorem consultWorks (src : Situated b.cap H t A F) (hot : Accessible b H t A F L X R)
    (seen : Cached b arg illustrate (cutData H t.gear A F L X R))
    (lo : L ≤ l) (lx : l < X) (xr : X ≤ r) (hi : r ≤ R) (endp : R ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    ∃ x y, Output H A l r a c x y ∧
      Work b p consult (.pair (atSplit H t A F L X R) (bounds l r a c))
        (answer (width H) (box A l r a c) x y) (allTime H t) := by
  let S := fromRight H A X R
  let v := view H A.length F
  have size := src.order
  have hp : width H+1 ≤ b.cap := by have := src.capacity; omega
  obtain ⟨T,ys,⟨U,W,fs,rs,gs,zs,leftS,rightS,base,stock⟩,enter⟩ := hot
  obtain ⟨z,panels,build⟩ := illustrateRun (Q := True) (p := arg) src
    (by omega : L ≤ X) (by omega : X ≤ R) endp (by omega : X-L ≤ A.length)
    (by omega) (fun _ => seen)
  have ready := seen.result build rfl
  have held := leftS.all _ lo (Nat.le_of_lt lx)
  have bi := Nat.sub_le_sub_left hi A.length
  have bx := Nat.sub_le_sub_left xr A.length
  have offered := rightS.all _ bi bx
  obtain ⟨d,hd,fd⟩ := panels.first.get hp src.array.forward src.valid size lo
    (Nat.le_of_lt lx) (by omega) panels.zero p
  obtain ⟨g,hg,fg⟩ := panels.second.get hp src.array.backward src.valid.reflect
    (by simpa using size) bi bx (by simp) panels.zero p
  have eq : S.row (r-X) = part (reflect (width H) A) (A.length-r) (A.length-X) := by
    change part _ (max (A.length-R) (A.length-X-(r-X))) _ = _
    rw [show max (A.length-R) (A.length-X-(r-X)) = A.length-r by omega]
    rfl
  have m : Matchup b H t S v T fs rs gs zs ys (part A l X) (r-X) a c :=
    ⟨src.ok,src.groups,src.jump,base,stock,by simp [S,fromRight],
      Nat.le_trans (part_sub ..).length_le size,by omega,ac,top⟩
  obtain ⟨k,out,best,att,run⟩ := selectAllRun m (src.valid.part _ _) panels.zero held
    (by rw [eq]; exact offered) hd (by rw [eq]; exact hg) p
  rw [eq] at best att
  obtain ⟨x,y,ok,rfl⟩ := glue src.valid (Nat.le_of_lt lx) xr (by omega)
    (Nat.le_of_lt ac) top best att
  let input := V.pair (atSplit H t A F L X R) (bounds l r a c)
  have h := Work.same b p input
  have get := (h.L.use (enter p)).fork (h.L.R.use ready.reframe)
  let saved := V.pair (savedCut t.u (dossier t H T ys)) (kit H t.u z)
  have e := Work.same b p (.pair saved input)
  have data := e.R.L.R
  have rect := e.R.R
  have left := data.R
  have strip := data.L.R.R.R
  have n := strip.L.R.R.L
  have cfg := e.L.R
  have fst := ((cfg.fork left.L.R).fork (rect.L.L.fork left.R.R)).use fd
  have snd := ((cfg.fork strip.L.R).fork ((n.minus rect.L.R).fork strip.R.R)).use fg
  have key := cfg.L.fork data.L.R.R
  have board := (e.R.L.L.L.L.fork key).fork e.L.L.R
  have ctx := (board.fork rect.R).fork (snd.fork cfg)
  have start := fst.fork ((rect.R.L.fork cfg.L.L).fork (cfg.fork ctx))
  exact ⟨_,_,ok,(get.keep (cfg.L.L.fork (start.use run))).weaken (by omega)⟩

def retrieve := selectSplit.seq consult
def retrieveTime (H : Nat) (t : Tuning) := selectCost H + allTime H t

theorem retrieveRun (src : Situated b.cap H t A F)
    (ready : Cached b arg populate (treeArgs H t A.length F 0 H))
    (seen : Cached b arg copyAll (treeArgs H t A.length F 0 H))
    (pow : Powers b H) (fast : Shortcuts b H) (lr : l < r) (rr : r ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    ∃ x y, Output H A l r a c x y ∧
      Work b p retrieve (.pair (treeArgs H t A.length F 0 H) (bounds l r a c))
        (answer (width H) (box A l r a c) x y) (retrieveTime H t) := by
  obtain ⟨L,X,R,lo,lx,xr,hi,endp,hot,c,select⟩ := pickRun src ready seen pow fast lr rr a c p
  obtain ⟨x,y,ok,r⟩ := consultWorks src hot c lo lx xr hi endp ac top p
  exact ⟨_,_,ok,select.seq r⟩

end RangeLIS.Report

/-!
Complete reporting runs in the source calculus.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def indexSetup (sched : Schedule) :=
  (root sched).seq ((startSearches.fork copyAll).seq (lit 0))

def recoverChain (sched : Schedule) : Code :=
  let q := arg.R.R.L
  let xs := (q.L.L.minus (lit 1)).fork q.L.R
  let ys := (q.R.L.minus (lit 1)).fork q.R.R
  ((root sched).fork (xs.fork ys)).seq retrieve

def setupTime (sched : Schedule) (H n : Nat) :=
  bootSteps H n + parameterCost H + (H+1+(seamCost H+treeTime H (tuning sched H) H)) +
    copyTime H (tuning sched H) H

variable {sched : Schedule} {b : Budget} {H n : Nat} {F : V} {A : List Nat} {q : Rect}

theorem answerCall (h : Running sched b n H A F) (extra : Cached b arg copyAll (treeArgs H (tuning sched H) A.length F 0 H))
    (ok : Legal n q) (p : Code) :
    ∃ x y, Output H A (q.l-1) q.r (q.a-1) q.b x y ∧
      Work b p (recoverChain sched) (input n A [q]) (answer (width H) (lenFor A q) x y) (retrieveTime H (tuning sched H)) := by
  obtain ⟨l,lr,r,a,ac,c⟩ := ok
  have := h.length
  have := h.source.order
  obtain ⟨left,right,ok,run⟩ := retrieveRun h.source h.warm extra h.powers h.fast
    (by omega : q.l-1 < q.r) (by omega) (by omega : q.a-1 < q.b) (by omega) p
  have e := Work.same b p (input n A [q])
  have one : 1 ≤ b.cap := by have := h.source.capacity; omega
  have w := e.R.R.L
  have boot := (e.L.fork e.R.L).use h.boot.reframe
  have z := Work.same b p (divideArgs H (tuning sched H).gear A.length F 0 H)
  have enter := boot.use ((z.L.L.L.L.L.use h.params.reframe).fork z)
  have x := (w.L.L.minus (Work.lit one)).fork w.L.R
  have y := (w.R.L.minus (Work.lit one)).fork w.R.R
  exact ⟨_,_,ok,(enter.fork (x.fork y)).use run⟩

theorem reportingRuns (sched : Schedule) (perm : Permutation n A) :
    ∃ m i, Run (limit n) (indexSetup sched) (indexSetup sched) (input n A []) blank (.num 0) m i ∧
      i ≤ (setupTime sched (logN n) n+1)*(indexSetup sched).nodes ∧
      ∀ q, Legal n q → ∃ x y r j,
        Output (logN n) A (q.l-1) q.r (q.a-1) q.b x y ∧
        Run (limit n) (recoverChain sched) (recoverChain sched) (input n A [q]) m
          (answer (width (logN n)) (lenFor A q) x y) r j ∧
        j ≤ (retrieveTime (logN n) (tuning sched (logN n))+1)*(recoverChain sched).nodes := by
  let H := logN n
  let t := tuning sched H
  let b0 : Budget := ⟨limit n,[]⟩
  obtain ⟨g,F,eq,src,enter⟩ := boot_steps (.wide sched) perm (indexSetup sched)
  subst g
  have hp := log_positive n
  have data : Situated (limit n) H t A F :=
    ⟨⟨src,hp,spanOK sched hp,by unfold limit rankDigits; omega⟩,tuned sched hp⟩
  have e := Work.same b0 (indexSetup sched) (input n A [])
  have x := Work.same b0 (indexSetup sched) (divideArgs H t.gear A.length F 0 H)
  have w := Work.same b0 (indexSetup sched) (treeArgs H t A.length F 0 H)
  have cap : 16*width H ≤ b0.cap := by
    change 16*width (logN n) ≤ 1024*(n+1)
    have := log_small n
    omega
  have small : width H ≤ b0.cap := by omega
  have gear := parameterRun sched hp cap (indexSetup sched)
  have select := (x.L.L.L.L.L.use gear).fork x
  have init := ((e.L.fork e.R.L).use enter).seq select
  have prep := populateRun (b := b0) data (by omega : 0+width H ≤ width H) (indexSetup sched)
  have load := w.R.L.L.L.L.L.use (arityRun small (indexSetup sched))
  have two : 2 ≤ b0.cap := by have : H+1 ≤ width H := Nat.lt_two_pow_self; omega
  have pair := w.R.L.L.L.L.L.fork w.R.L.L.L.L.R.L
  have cuts := pair.use (seamRun two small (indexSetup sched))
  have extra := copyAllRun (b := b0) data (by omega : 0+width H ≤ width H) (indexSetup sched)
  have cold : Work b0 (indexSetup sched) (indexSetup sched) (input n A []) (.num 0) (setupTime sched H n) :=
    (init.seq (((load.fork (cuts.fork prep)).fork extra).seq Work.zero)).weaken
      (by unfold setupTime t H; omega)
  obtain ⟨m,i,run,steps⟩ := cold.cold
  obtain ⟨K,_,full,hot⟩ := run.filled (CompleteCache.empty _)
  let b : Budget := ⟨limit n,K⟩
  have fresh := Work.same b (indexSetup sched) (input n A [])
  have warm := hot.cached.before.before.after (fresh.L.fork fresh.R.L)
  have boot := warm.result enter rfl
  have params := hot.cached.before.after ((fresh.L.fork fresh.R.L).use boot)
  have gear' := (Fast.recover params.fork.1 x.L.L.L.L.L rfl).result gear rfl
  have starts := (Fast.recover hot.cached init rfl).before.fork
  have running := starts.1.fork
  have powers := powersReady (b := b) small (Fast.recover running.1 w.R.L.L.L.L.L rfl)
  have fast := seamReady (b := b) two small (Fast.recover running.2.fork.1 pair rfl)
  have ready : Running sched b n H A F :=
    ⟨perm.size,data,boot.reframe,gear'.reframe,running.2.fork.2.frame _,powers,fast⟩
  refine ⟨m,i,run,steps,?_⟩
  intro q ok
  obtain ⟨x,y,ok',z⟩ := answerCall ready (starts.2.frame _) ok (recoverChain sched)
  obtain ⟨r,j,k,le⟩ := full.run z
  exact ⟨_,_,_,_,ok',k,le⟩

end RangeLIS.Report
