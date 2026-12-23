module

public import RangeLIS.Strings

@[expose] public section

/-!
First-letter trees with chains. Gather a suffix of the first-letter domain.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def Chart (Q : Prop) (b : Budget) (H u : Nat) (w : List Nat) : Nat → Nat → V → Prop
  | s, 0, v => Exhibits Q b H u w s (env w s (s+width 0)) v.left
  | s, d+1, v => Exhibits Q b H u w s (env w s (s+width (d+1))) v.left ∧
      Chart Q b H u w s d v.right.left ∧ Chart Q b H u w (s+width d) d v.right.right

def kit (H u : Nat) (z : V) := V.pair (dim H u) z

def collectArgs (v z : V) (H u i d : Nat) :=
  V.pair v (.pair (.pair (.num i) (.num (width d))) (kit H u z))

def collectBody : Code :=
  let v := arg.L
  let i := arg.R.L.L
  let w := arg.R.L.R
  let cfg := arg.R.R
  let half := w.quot (lit 2)
  let down := fun (c k : Code) => (c.fork ((k.fork half).fork cfg)).seq .again
  let left := (((down v.R.L i).fork v.R.R.L).fork cfg.L).seq fuse
  let right := down v.R.R (i.minus half)
  .test (i.less w) (.test i (.test (i.less half) left right) v.L) cfg.R

def collectRows := Code.fn collectBody
def collectCost (H u d : Nat) := (d+1)*(fuseCost H u+1)

variable {Q : Prop} {b : Budget} {p : Code} {H u s d a j : Nat}
  {w : List Nat} {v x y z : V}

def Blank (Q : Prop) (b : Budget) (H u : Nat) (v : V) :=
  Exhibits Q b H u [] 0 (fun _ => 0) v

theorem Chart.root (h : Chart Q b H u w s d v) :
    Exhibits Q b H u w s (env w s (s+width d)) v.left := by
  cases d with
  | zero => exact h
  | succ => exact h.1

theorem Chart.skip (h : Chart Q b H u w s d v) (out : ¬(s < a ∧ a ≤ s+width d)) :
    Chart Q b H u (a::w) s d v := by
  induction d generalizing v s with
  | zero =>
    rw [Chart,untouched out]
    exact h.root.transfer (List.sublist_cons_self a _) (Nat.le_refl _)
  | succ d ih =>
    rw [Chart,untouched out]
    have := width_next d
    exact ⟨h.root.transfer (List.sublist_cons_self a _) (Nat.le_refl _),
      ih h.2.1 (by omega),ih h.2.2 (by omega)⟩

theorem Seen.nz {f g k : Code} (s : Seen Q b f (.test p g k) x) (w : Wire b f p x (.num j))
    (ne : j ≠ 0) : Seen Q b f g x := fun q => (s q).yes w ne

theorem collectRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (zero : Blank Q b H u z) (tree : Chart Q b H u w s d v)
    (lo : s ≤ a) (hi : a ≤ s+width d)
    (hot : Seen Q b p collectRows (collectArgs v z H u (a-s) d)) :
    ∃ y, Exhibits Q b H u w a (env w a (s+width d)) y ∧
      Work b p collectRows (collectArgs v z H u (a-s) d) y (collectCost H u d) := by
  induction d using Nat.strongRecOn generalizing v s with
  | ind d ih =>
    have cost : 1 ≤ collectCost H u d :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have e := Work.same b collectBody (collectArgs v z H u (a-s) d)
    by_cases lt : a-s < width d
    case neg =>
      have eq : env w a (s+width d) = fun _ => 0 := funext (env_empty w (by omega))
      rw [eq]
      exact ⟨_,Exhibits.zero zero w a,Work.weaken
        (Work.enter (e.R.L.L.ge e.R.L.R (by omega) e.R.R.R)) cost⟩
    by_cases same : a = s
    · subst a
      rw [Nat.sub_self] at e ⊢
      exact ⟨_,tree.root,Work.weaken
        (Work.enter (e.R.L.L.lt e.R.L.R (width_pos _) (e.R.L.L.iszero e.L.L))) cost⟩
    have c := (hot.body.lt e.R.L.L e.R.L.R lt).nz e.R.L.L (by omega)
    cases d with
    | zero => rw [width_zero] at lt; omega
    | succ d =>
      have hw := width_next d
      have endpos : s+width d+width d = s+width (d+1) := by omega
      have m := (e.R.L.R.quot (Work.lit two)).out (congrArg V.num (width_half d))
      rw [←endpos]
      by_cases l : a-s < width d
      · have next := e.L.R.L.fork ((e.R.L.L.fork m).fork e.R.R)
        have now := c.lt e.R.L.L m l
        obtain ⟨x,ex,r⟩ := ih d (by omega) tree.2.1 lo (by omega)
          ((now.before.left.left.after next).next)
        have both := (((next.use r.again).fork e.L.R.R.L).fork e.R.R.L)
        obtain ⟨res,ok,run⟩ := fuseRun two cap len ex tree.2.2.root (by omega)
          (Nat.le_add_right ..) (now.after both)
        refine ⟨_,ok,?_⟩
        exact Work.weaken (Work.enter (e.R.L.L.lt e.R.L.R lt
          (e.R.L.L.nz (by omega) (e.R.L.L.lt m l (both.seq run)))))
          (by unfold collectCost; rw [Nat.succ_mul (d+1)]; omega)
      · have k := (e.R.L.L.minus m).out
          (congrArg V.num (show a-s-width d = a-(s+width d) by omega))
        have next := e.L.R.R.fork ((k.fork m).fork e.R.R)
        obtain ⟨x,ex,r⟩ := ih d (by omega) tree.2.2 (by omega) (by omega)
          (((c.ge e.R.L.L m (by omega)).after next).next)
        refine ⟨_,ex,?_⟩
        exact Work.weaken (Work.enter (e.R.L.L.lt e.R.L.R lt
          (e.R.L.L.nz (by omega) (e.R.L.L.ge m (by omega) (next.use r.again)))))
          (by unfold collectCost; rw [Nat.succ_mul (d+1)]; omega)

def below : Nat → Nat → V → Nat → V
  | _, 0, v, _ => v
  | 0, _+1, v, _ => v
  | d+1, j+1, v, i =>
    if i < width d then below d j v.right.left i else below d j v.right.right (i-width d)

def moveBody : Code :=
  let n := arg.R.L.L
  let m := n.quot (lit 2)
  let w := arg.R.L.R
  let i := arg.R.R
  let down := fun (v j : Code) => (v.fork ((m.fork w).fork j)).seq .again
  .test (w.less n)
    (.test (i.less m) (down arg.L.R.L i) (down arg.L.R.R (i.minus m))) arg.L

def move := Code.fn moveBody

theorem moveRun (two : 2 ≤ b.cap) (v : V) (d j i : Nat) (p : Code) :
    Work b p move (unitArgs v d j i) (below d j v i) (d+1) := by
  induction j generalizing d v i with
  | zero =>
    have e := Work.same b moveBody (unitArgs v d 0 i)
    rw [below]
    have le : width d ≤ step d 0 := Nat.le_refl _
    exact Work.weaken (Work.enter (e.R.L.R.ge e.R.L.L le e.L)) (Nat.succ_le_succ (Nat.zero_le _))
  | succ j ih =>
    have e := Work.same b moveBody (unitArgs v d (j+1) i)
    cases d with
    | zero =>
      have le : width 0 ≤ step 0 (j+1) := by simp [step]
      exact Work.enter (e.R.L.R.ge e.R.L.L le e.L)
    | succ d =>
      have m := (e.R.L.L.quot (Work.lit two)).out (congrArg V.num (width_half d))
      apply Work.enter
      apply e.R.L.R.lt e.R.L.L (width_lt (by omega : d+1-(j+1)<d+1))
      have z := m.fork (e.R.L.R.out (congrArg V.num (scale_diff d j)))
      rw [below]
      split
      · next l =>
          exact e.R.R.lt m l ((e.L.R.L.fork (z.fork e.R.R)).use (ih v.right.left d i).again)
      · next l =>
          exact e.R.R.ge m (by omega) ((e.L.R.R.fork (z.fork (e.R.R.minus m))).use (ih v.right.right d (i-width d)).again)

def bandArgs (v z : V) (H u d i : Nat) := unitArgs (.pair v (kit H u z)) d u i

def display : Code :=
  let v := arg.L.L
  let slot := arg.R.L.R
  let i := arg.R.R
  let edge := Code.test ((lit 1).less slot) (i.plus slot) i
  let showOne := (v.fork ((edge.fork arg.R.L.L).fork arg.L.R)).seq collectRows
  showOne.fork ((v.fork arg.R).seq move)

def showBand := Code.fn display
def bandCost (H u : Nat) := collectCost H u H+(H+1)+1

theorem displayRun {i : Nat} (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (zero : Blank Q b H u z) (tree : Chart Q b H u w s d v) (dh : d ≤ H)
    (top : i+step d u ≤ width d) (hot : Seen Q b p showBand (bandArgs v z H u d i)) :
    ∃ y, Exhibits Q b H u w (lower s d u i) (band w s d u i) y ∧
      Work b p showBand (bandArgs v z H u d i) (.pair y (below d u v i)) (bandCost H u) := by
  have e := Work.same b display (bandArgs v z H u d i)
  have one : 1 ≤ b.cap := by omega
  have dx : width d ≤ b.cap := Nat.le_trans (width_mono dh) cap
  have j : Wire b display
      (.test ((lit 1).less arg.R.L.R) (arg.R.R.plus arg.R.L.R) arg.R.R)
      (bandArgs v z H u d i) (.num (lower s d u i-s)) := by
    unfold lower Fast.skip
    by_cases stop : d ≤ u
    · have eq : step d u = 1 := by rw [step,Nat.sub_eq_zero_of_le stop,width_zero]
      rw [ite_eq_left stop,show s+i+0-s = i by omega]
      exact (Work.lit one).ge e.R.L.R (Nat.le_of_eq eq) e.R.R
    · rw [ite_eq_right stop,show s+i+step d u-s = i+step d u by omega]
      have lt : 1 < step d u := width_lt (by omega : 0 < d-u)
      exact (Work.lit one).lt e.R.L.R lt (e.R.R.plus e.R.L.R (by omega))
  have start := e.L.L.fork ((j.fork e.R.L.L).fork e.L.R)
  obtain ⟨y,h,r⟩ := collectRun two cap len zero tree (by unfold lower; omega)
    (bandEnd top s) (hot.body.left.after start)
  have go := (e.L.L.fork e.R).use (moveRun two v d u i display)
  have c := Nat.mul_le_mul_right (fuseCost H u+1) (show d+1 ≤ H+1 by omega)
  exact ⟨_,h,(Work.enter ((start.use r).fork go)).weaken (by unfold bandCost collectCost; omega)⟩

end RangeLIS.Report

/-!
Precompute one band per digit choice at every new outer node.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def Stocked (Q : Prop) (b : Budget) (H u : Nat) (z : V) (d : Nat) (v : V) :=
  ∀ i, aligned (step d u) i → i+step d u ≤ width d →
    Seen Q b arg showBand (bandArgs v z H u d i)

def Equipped (Q : Prop) (b : Budget) (H u : Nat) (z : V) : Nat → V → Prop
  | 0, v => Stocked Q b H u z 0 v
  | d+1, v => Stocked Q b H u z (d+1) v ∧ Equipped Q b H u z d v.right.left ∧
      Equipped Q b H u z d v.right.right

structure Catalog (Q : Prop) (b : Budget) (H u : Nat) (z : V) (w : List Nat)
    (s d : Nat) (v : V) : Prop where
  tree : Chart Q b H u w s d v
  hot : Equipped Q b H u z d v

variable {Q : Prop} {b : Budget} {p : Code} {H u s d a i j : Nat}
  {w : List Nat} {v x y z : V}

theorem Catalog.root (h : Catalog Q b H u z w s d v) : Stocked Q b H u z d v := by
  cases d with
  | zero => exact h.hot
  | succ => exact h.hot.1

theorem Catalog.left (h : Catalog Q b H u z w s (d+1) v) :
    Catalog Q b H u z w s d v.right.left := ⟨h.tree.2.1,h.hot.2.1⟩

theorem Catalog.right (h : Catalog Q b H u z w s (d+1) v) :
    Catalog Q b H u z w (s+width d) d v.right.right := ⟨h.tree.2.2,h.hot.2.2⟩

theorem Catalog.skip (h : Catalog Q b H u z w s d v) (out : ¬(s < a ∧ a ≤ s+width d)) :
    Catalog Q b H u z (a::w) s d v := ⟨h.tree.skip out,h.hot⟩

theorem Catalog.child (h : Catalog Q b H u z w s d v) (al : aligned (step d j) i)
    (top : i+step d j ≤ width d) :
    Catalog Q b H u z w (s+i) (d-j) (below d j v i) := by
  induction j generalizing v s d i with
  | zero =>
    have eq : i = 0 := by simp only [step,Nat.sub_zero] at top; omega
    rwa [eq,Nat.add_zero,Nat.sub_zero,below]
  | succ j ih =>
    cases d with
    | zero =>
      have eq : i = 0 := by simpa [step] using top
      rwa [eq,Nat.add_zero,Nat.zero_sub,below]
    | succ d =>
      rw [scale_diff] at al top
      rw [width_next] at top
      rw [Nat.succ_sub_succ,below]
      by_cases lt : i < width d
      · rw [ite_eq_left lt]
        exact ih h.left al (al.next (end_aligned ..) lt)
      rw [ite_eq_right lt,show s+i=s+width d+(i-width d) by omega]
      exact ih h.right ((end_aligned ..).minus al) (by omega)

def armArgs (v z : V) (H u d : Nat) :=
  V.pair v (.pair (.num (width d)) (kit H u z))

def arm : Code :=
  let cfg := arg.R.R
  let radix := cfg.L.R
  let list := (arg.L.fork cfg).fork (arg.R.L.fork radix)
  ((list.seq (prepare showBand)).fork arg.L).R

def armCost (H u : Nat) := prepCost u (bandCost H u)

theorem armRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (zero : Blank Q b H u z) (tree : Chart Q b H u w s d v) (dh : d ≤ H)
    (saw : Seen Q b p arm (armArgs v z H u d)) :
    Work b p arm (armArgs v z H u d) v (armCost H u) ∧ Stocked Q b H u z d v := by
  have e := Work.same b p (armArgs v z H u d)
  have list := (e.L.fork e.R.R).fork (e.R.L.fork e.R.R.L.R)
  have seen := saw.before.left.after list
  have ⟨run,done⟩ := prepareRun (v := .pair v (kit H u z)) (k := bandCost H u)
    (P := fun i => Seen Q b arg showBand (bandArgs v z H u d i))
    (by omega : 1 ≤ b.cap) (Nat.le_trans (width_mono dh) cap)
    (fun i _ top f c => by
      obtain ⟨y,_,r⟩ := displayRun two cap len zero tree dh top c
      exact ⟨⟨_,r⟩,fun q => (c q).frame _⟩) seen
  exact ⟨((list.use run).fork e.L).R,done⟩

theorem Catalog.call (h : Catalog True b H u z w s d v)
    (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (zero : Blank True b H u z) (dh : d ≤ H)
    (al : aligned (step d u) i) (top : i+step d u ≤ width d) (p : Code) :
    ∃ y, Exhibits True b H u w (lower s d u i) (band w s d u i) y ∧
      Wire b p showBand (bandArgs v z H u d i) (.pair y (below d u v i)) := by
  have c := h.root i al top
  obtain ⟨y,r,run⟩ := displayRun two cap len zero h.tree dh top c
  exact ⟨_,r,((c trivial).result run rfl).reframe⟩

theorem Chart.emptyShift (root : Chart Q b H u [] s d v) (i : Nat) :
    Chart Q b H u [] i d v := by
  induction d generalizing v s i with
  | zero => exact Exhibits.zero root.root _ _
  | succ d ih => exact ⟨Exhibits.zero root.root _ _,ih root.2.1 _,ih root.2.2 _⟩

def baseInput (z : V) (H u d : Nat) := V.pair (.num (width d)) (kit H u z)

def startBody : Code :=
  let half := arg.L.quot (lit 2)
  let smaller := (half.fork arg.R).seq .again
  let branch := smaller.keep (arg.L.fork arg.L)
  let body := Code.test ((lit 1).less arg.L) branch (lit 0)
  ((arg.R.R.fork body).fork arg).seq arm

def startChart := Code.fn startBody

def startTime (H u d : Nat) := (d+1)*(armCost H u+1)

theorem startChartRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (zero : Blank Q b H u z)
    (dh : d ≤ H) (seen : Seen Q b p startChart (baseInput z H u d)) (s : Nat) :
    ∃ v, Catalog Q b H u z [] s d v ∧ Work b p startChart (baseInput z H u d) v (startTime H u d) := by
  have one : 1 ≤ b.cap := by omega
  induction d generalizing s with
  | zero =>
    have e := Work.same b startBody (baseInput z H u 0)
    let v := V.pair z (.num 0)
    have t : Chart Q b H u [] s 0 v := Exhibits.zero zero [] s
    have init : Wire b startBody _ (baseInput z H u 0) (armArgs v z H u 0) :=
      (e.R.R.fork ((Work.lit one).ge (r := (((arg.L.quot (lit 2)).fork arg.R).seq .again).keep
        (arg.L.fork arg.L)) e.L (Nat.le_refl _) Work.zero)).fork e
    obtain ⟨r,h⟩ := armRun two cap (Nat.zero_le _) zero t dh (seen.body.after init)
    exact ⟨_,⟨t,h⟩,(Work.enter (init.use r)).weaken (by simp [startTime])⟩
  | succ d ih =>
    have e := Work.same b startBody (baseInput z H u (d+1))
    have lo : 1 < width (d+1) := width_lt (Nat.succ_pos d)
    have m := (e.L.quot (Work.lit two)).out (congrArg V.num (width_half d))
    have c := seen.body.before.left.right.lt (Work.lit one) e.L lo
    obtain ⟨x,h,r⟩ := ih (by omega) ((c.before.left.after (m.fork e.R)).next) s
    have f := Work.same b startBody (V.pair x (baseInput z H u (d+1)))
    have kids := ((m.fork e.R).use r.again).keep (f.L.fork f.L)
    have init := (e.R.R.fork ((Work.lit one).lt (s := lit 0) e.L lo kids)).fork e
    let v := V.pair z (.pair x x)
    have t : Chart Q b H u [] s (d+1) v :=
      ⟨Exhibits.zero zero [] s,h.tree,h.tree.emptyShift _⟩
    obtain ⟨r',hot⟩ := armRun two cap (Nat.zero_le _) zero t dh (seen.body.after init)
    exact ⟨_,⟨t,hot,h.hot,h.hot⟩,(Work.enter (init.seq r')).weaken
      (by unfold startTime; rw [Nat.succ_mul (d+1)]; omega)⟩

def closeNode : Code :=
  let rows := arg.L.L.L.fork arg.L.R.L
  let res := (rows.fork arg.R.R.L).seq fuse
  ((res.fork arg.L).fork arg.R).seq arm

def closeCost (H u : Nat) := fuseCost H u + armCost H u

theorem closeRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (len : w.length ≤ b.cap) (zero : Blank Q b H u z)
    (l : Catalog Q b H u z w s d x) (r : Catalog Q b H u z w (s+width d) d y) (dh : d+1 ≤ H)
    (seen : Seen Q b p closeNode (armArgs (.pair x y) z H u (d+1))) :
    ∃ v, Catalog Q b H u z w s (d+1) v ∧
      Work b p closeNode (armArgs (.pair x y) z H u (d+1)) v (closeCost H u) := by
  have e := Work.same b p (armArgs (.pair x y) z H u (d+1))
  have setup := (e.L.L.L.fork e.L.R.L).fork e.R.R.L
  obtain ⟨f,a,run⟩ := fuseRun two cap len l.tree.root r.tree.root (Nat.le_add_right ..)
    (Nat.le_add_right ..) (seen.before.left.left.after setup)
  have eq : s+width d+width d = s+width (d+1) := by rw [width_next,Nat.add_assoc]
  rw [eq] at a
  have input := ((setup.use run).fork e.L).fork e.R
  have t : Chart Q b H u w s (d+1) (.pair f (.pair x y)) := ⟨a,l.tree,r.tree⟩
  have ⟨c,h⟩ := armRun two cap len zero t dh (seen.after input)
  exact ⟨_,⟨t,h,l.hot,r.hot⟩,input.seq c⟩

end RangeLIS.Report

/-!
Path copying and preparing all the bands introduced by a letter.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def editArgs (v r z : V) (H u i d : Nat) :=
  V.pair v (.pair (.pair (.num i) (.num (width d))) (.pair r (kit H u z)))

def editStep : Code :=
  let v := arg.L
  let i := arg.R.L.L
  let n := arg.R.L.R
  let half := n.quot (lit 2)
  let down := fun (c j : Code) => (c.fork ((j.fork half).fork arg.R.R)).seq .again
  let left := (down v.R.L i).fork v.R.R
  let right := v.R.L.fork (down v.R.R (i.minus half))
  (.test (half.less i) right left : Code).fork (n.fork arg.R.R.R)

def editBody :=
  let n := arg.R.L.R
  let leaf := ((arg.R.R.L.fork (lit 0)).fork (n.fork arg.R.R.R)).seq arm
  Code.test ((lit 1).less n) (editStep.seq closeNode) leaf

def edit := Code.fn editBody

def editTime (H u d : Nat) := (d+1)*(closeCost H u+1)

variable {Q : Prop} {b : Budget} {p : Code} {H u s d a : Nat}
  {w : List Nat} {v x y z : V}

theorem editRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : (a::w).length ≤ b.cap)
    (zero : Blank Q b H u z) (h : Catalog Q b H u z w s d v)
    (row : Exhibits Q b H u (a::w) (a-1) (start a w) x)
    (lo : s < a) (hi : a ≤ s+width d) (dh : d ≤ H)
    (seen : Seen Q b p edit (editArgs v x z H u (a-s) d)) :
    ∃ y, Catalog Q b H u z (a::w) s d y ∧
      Work b p edit (editArgs v x z H u (a-s) d) y (editTime H u d) := by
  have one : 1 ≤ b.cap := by omega
  induction d generalizing s v with
  | zero =>
    have e := Work.same b editBody (editArgs v x z H u (a-s) 0)
    have m : width 0 ≤ 1 := Nat.le_refl _
    have leaf := (e.R.R.L.fork Work.zero).fork (e.R.L.R.fork e.R.R.R)
    have rv : Chart Q b H u (a::w) s 0 (.pair x (.num 0)) := by
      rw [width_zero] at hi
      have eq : a = s+1 := by omega
      have goal : env (a::w) s (s+width 0) = start a w := by
        rw [eq,width_zero]; exact funext (env_leaf w s)
      rw [Chart,goal,show s = a-1 by omega]
      exact row
    obtain ⟨run,hot⟩ := armRun two cap len zero rv dh
      ((seen.body.ge (Work.lit one) e.R.L.R m).after leaf)
    refine ⟨_,⟨rv,hot⟩,?_⟩
    exact Work.weaken (Work.enter ((Work.lit one).ge e.R.L.R m (leaf.use run)))
      (by simp only [editTime,closeCost]; omega)
  | succ d ih =>
    have e := Work.same b editBody (editArgs v x z H u (a-s) (d+1))
    have hw := width_next d
    have lt : 1 < width (d+1) := width_lt (Nat.succ_pos d)
    have half := (e.R.L.R.quot (Work.lit two)).out (congrArg V.num (width_half d))
    have c := seen.body.lt (Work.lit one) e.R.L.R lt
    have cfg := e.R.L.R.fork e.R.R.R
    by_cases right : width d < a-s
    · have k := (e.R.L.L.minus half).out (congrArg V.num
        (show a-s-width d = a-(s+width d) by omega))
      have go := e.L.R.R.fork ((k.fork half).fork e.R.R)
      obtain ⟨y,h',r⟩ := ih h.right (by omega) (by omega) (by omega)
        (((c.before.left.lt half e.R.L.L right).right.after go).next)
      have submit : Work b editBody editStep _ (armArgs (.pair v.right.left y) z H u (d+1))
          (0+editTime H u d+0) :=
        (half.lt e.R.L.L right (e.L.R.L.fork (go.use r.again))).fork cfg
      obtain ⟨w',done,z'⟩ := closeRun two cap len zero (h.left.skip (by omega)) h' dh (c.after submit)
      exact ⟨_,done,Work.weaken (Work.enter ((Work.lit one).lt e.R.L.R lt (submit.seq z')))
        (by unfold editTime; rw [Nat.succ_mul (d+1)]; omega)⟩
    · have go := e.L.R.L.fork ((e.R.L.L.fork half).fork e.R.R)
      obtain ⟨y,h',r⟩ := ih h.left lo (by omega) (by omega)
        (((c.before.left.ge half e.R.L.L (by omega)).left.after go).next)
      have submit : Work b editBody editStep _ (armArgs (.pair y v.right.right) z H u (d+1))
          (editTime H u d+0+0) :=
        (half.ge e.R.L.L (by omega) ((go.use r.again).fork e.L.R.R)).fork cfg
      obtain ⟨w',done,z'⟩ := closeRun two cap len zero h' (h.right.skip (by omega)) dh (c.after submit)
      exact ⟨_,done,Work.weaken (Work.enter ((Work.lit one).lt e.R.L.R lt (submit.seq z')))
        (by unfold editTime; rw [Nat.succ_mul (d+1)]; omega)⟩

def add : Code :=
  let cfg := arg.R.R
  let row := ((arg.seq collectRows).fork (cfg.L.fork arg.R.L.L)).seq firstLetter
  (arg.L.fork (arg.R.L.fork (row.fork cfg))).seq edit

def addTime (H u : Nat) := collectCost H u H + firstCost H u + editTime H u H

theorem addRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : (a::w).length ≤ b.cap)
    (zero : Blank Q b H u z) (h : Catalog Q b H u z w 0 H v)
    (lo : 0 < a) (hi : a ≤ width H) (bd : Bounded (width H) w)
    (seen : Seen Q b p add (collectArgs v z H u a H)) :
    ∃ y, Catalog Q b H u z (a::w) 0 H y ∧
      Work b p add (collectArgs v z H u a H) y (addTime H u) := by
  have e := Work.same b p (collectArgs v z H u a H)
  have cfg := e.R.R
  have c := seen.before.right.right.left
  have small : w.length ≤ b.cap := by rw [List.length_cons] at len; omega
  obtain ⟨x,hx,t⟩ := collectRun two cap small zero h.tree (Nat.zero_le a) (by simpa using hi)
    (c.before.left.after e)
  have eq : env w a (width H) = score w a := funext (env_score (fun i hi => (bd i hi).2) a)
  rw [Nat.zero_add,eq] at hx
  have start := (e.use t).fork (cfg.L.fork e.R.L.L)
  obtain ⟨y,hy,w'⟩ := firstRun two cap len (by omega : a-1 < a) hi hx (c.after start)
  have next := e.L.fork (e.R.L.fork ((start.seq w').fork cfg))
  obtain ⟨res,ok,work⟩ := editRun two cap len zero h hy lo (by simpa using hi) (Nat.le_refl _)
    (seen.after next)
  exact ⟨_,ok,(next.seq work).weaken (by unfold addTime; omega)⟩

end RangeLIS.Report

/-!
Construct all suffix versions by one call. The recurrence pays for each letter once.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def suffixArgs (H u : Nat) (z v : V) (l r : Nat) :=
  V.pair (.pair (kit H u z) v) (.pair (.num l) (.num r))

def suffixBody : Code :=
  let cfg := arg.L.L
  let n := cfg.L.L
  let l := arg.R.L
  let r := arg.R.R
  let old := (arg.L.fork ((l.plus (lit 1)).fork r)).seq .again
  let x := (arg.L.R.fork l).seq accessCode
  .test (l.less r) ((old.fork ((x.fork n).fork cfg)).seq add)
    ((n.fork cfg).seq startChart)

def suffix := Code.fn suffixBody

def versions (Q : Prop) (b : Budget) (H u : Nat) (z v : V) (l r : Nat) :=
  ∀ i, l ≤ i → i ≤ r → Seen Q b arg suffix (suffixArgs H u z v i r)

def insertTime (H u : Nat) := H+1+addTime H u+1
def versionsTime (H u d : Nat) := startTime H u H+1+d*insertTime H u

variable {Q : Prop} {b : Budget} {p : Code} {H u l r i : Nat}
  {A : List Nat} {z v : V}

theorem suffixRun {l : Nat} (hp : width H+1 ≤ b.cap)
    (src : Reader H v A) (valid : Bounded (width H) A) (size : A.length ≤ width H)
    (lr : l ≤ r) (rr : r ≤ A.length) (zero : Blank Q b H u z)
    (seen : Seen Q b p suffix (suffixArgs H u z v l r)) :
    versions Q b H u z v l r ∧
    ∃ y, Catalog Q b H u z (part A l r) 0 H y ∧
      Work b p suffix (suffixArgs H u z v l r) y (versionsTime H u (r-l)) := by
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  have cap : width H ≤ b.cap := by omega
  have e := Work.same b suffixBody (suffixArgs H u z v l r)
  have cfg := e.L.L
  have whole : Seen Q b arg suffix (suffixArgs H u z v l r) := fun q => (seen q).frame _
  by_cases lt : l < r
  · have hh : l < A.length := by omega
    have hit := List.getElem?_eq_getElem hh
    have plus := e.R.L.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega : l+1 ≤ b.cap)
    have load := e.L.fork (plus.fork e.R.R)
    have c := seen.body.lt e.R.L e.R.R lt
    obtain ⟨vs,y,tree,rn⟩ := suffixRun hp src valid size (by omega : l+1 ≤ r) rr zero
      ((c.before.left.after load).next)
    have x := (e.L.R.fork e.R.L).use (src hp suffixBody _ _ hit)
    have old := load.use rn.again
    have both := old.fork ((x.fork cfg.L.L).fork cfg)
    obtain ⟨lo,hi⟩ := valid _ (List.mem_of_getElem? hit)
    have len : (A[l]::part A (l+1) r).length ≤ b.cap := by
      rw [List.length_cons,part_length rr]; omega
    obtain ⟨v',h,w⟩ := addRun two cap len zero tree lo hi (valid.part (l+1) r) (c.after both)
    refine ⟨?_,v',by rw [part_cons hit lt]; exact h,?_⟩
    · intro i li ir
      by_cases eq : i = l
      · subst i; exact whole
      exact vs i (by omega) ir
    · exact Work.weaken (Work.enter (e.R.L.lt e.R.R lt (both.seq w)))
        (by unfold versionsTime; rw [show r-l = r-(l+1)+1 by omega,Nat.succ_mul]; unfold insertTime; omega)
  have eq : l = r := by omega
  subst r
  have start := cfg.L.L.fork cfg
  obtain ⟨v',t,h⟩ := startChartRun two cap zero (Nat.le_refl H)
    ((seen.body.ge e.R.L e.R.R (Nat.le_refl _)).after start) 0
  have empty : part A l l = [] := List.eq_nil_of_length_eq_zero (by rw [part_length rr,Nat.sub_self])
  refine ⟨?_,v',by rw [empty]; exact t,?_⟩
  · intro i li ir
    rwa [Nat.le_antisymm ir li]
  · rw [versionsTime,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
    exact Work.enter (e.R.L.ge e.R.R (Nat.le_refl _) (start.use h))
termination_by r-l
decreasing_by omega

theorem versions.get (h : versions True b H u z v l r)
    (hp : width H+1 ≤ b.cap) (src : Reader H v A) (valid : Bounded (width H) A)
    (size : A.length ≤ width H) (li : l ≤ i) (ir : i ≤ r) (rr : r ≤ A.length)
    (zero : Blank True b H u z) (p : Code) :
    ∃ y, Catalog True b H u z (part A i r) 0 H y ∧ Wire b p suffix (suffixArgs H u z v i r) y := by
  have c := h i li ir
  obtain ⟨y,t,w⟩ := (suffixRun hp src valid size ir rr zero c).2
  exact ⟨y,t,((c trivial).result w rfl).reframe⟩

def histories : Code :=
  let start := fun (cfg v : Code) =>
    (((cfg.fork v.L.R).fork v.R).seq suffix)
  let left := arg.R.R.R
  let right := arg.R.R.L.R.R.R
  let cfg := (left.L.L.R.L.fork arg.R.L).fork arg.L
  let both := (start cfg left).fork (start cfg right)
  (both.fork cfg).R

def illustrateBody :=
  let sh := arg.R.R.L.L
  let prep := (sh.L.fork (sh.R.L.fork arg.L)).seq makeBlank
  scaleCut.seq (prep.keep histories)

def illustrate := Code.fn illustrateBody

def sidesTime (H u D : Nat) :=
  u+1+(emptyCost H u+(versionsTime H u D + versionsTime H u D))+1

structure Panels (Q : Prop) (b : Budget) (H u : Nat) (A : List Nat) (F z : V)
    (L X R : Nat) : Prop where
  zero : Blank Q b H u z
  first : versions Q b H u z (view H 0 F) L X
  second : versions Q b H u z (view H A.length F) (A.length-R) (A.length-X)

variable {t : Tuning} {D L X R : Nat} {F : V}

theorem versionsMono (H u : Nat) {a d : Nat} (le : a ≤ d) :
    versionsTime H u a ≤ versionsTime H u d :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem illustrateRun (src : Situated b.cap H t A F) (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D)
    (seen : Seen Q b p illustrate (cutData H t.gear A F L X R)) :
    ∃ z, Panels Q b H t.u A F z L X R ∧
      Work b p illustrate (cutData H t.gear A F L X R) (kit H t.u z) (sidesTime H t.u D) := by
  have hp : width H+1 ≤ b.cap := by have := src.capacity; omega
  have u : width t.u ≤ b.cap := by
    apply Nat.le_trans (width_mono src.ok.stride)
    rw [width_next]
    have := src.capacity
    omega
  let d := cutData H t.gear A F L X R
  have e := Work.same b illustrateBody d
  have start := (e.L.L.use (arityRun u illustrateBody)).fork e
  have c := seen.body.after start
  let a := V.pair (.num (width t.u)) d
  have f := Work.same b illustrateBody a
  have sh := f.R.R.L.L
  have pre := sh.L.fork (sh.R.L.fork f.L)
  obtain ⟨z,zero,r⟩ := makeBlankRun (src.two (b := b)) (by omega) (c.before.left.after pre)
  have new := pre.use r
  have w := Work.same b illustrateBody (V.pair z a)
  have left := w.R.R.R
  have right := w.R.R.L.R.R.R
  have cfg := (left.L.L.R.L.fork w.R.L).fork w.L
  have both := (c.after (new.fork f)).before.left
  have call := (cfg.fork left.L.R).fork left.R
  have next := (cfg.fork right.L.R).fork right.R
  have rev : A.length-R ≤ A.length-X := by omega
  obtain ⟨x,_,_,sx⟩ := suffixRun hp src.array.forward src.valid src.order lx (by omega) zero
    (both.left.after call)
  obtain ⟨y,_,_,sy⟩ := suffixRun hp src.array.backward src.valid.reflect (by simpa using src.order)
    rev (by simp) zero (both.right.after next)
  have prep := (((call.use sx).fork (next.use sy)).fork cfg).R
  have run := Work.enter (f := p) (start.seq (new.keep prep))
  have c1 := versionsMono H t.u ls
  have c2 := versionsMono H t.u (show A.length-X-(A.length-R) ≤ D by omega)
  exact ⟨_,⟨zero,x,y⟩,run.weaken (by unfold sidesTime; omega)⟩

end RangeLIS.Report

/-!
Prepare a mirror traversal of the position tree and use the same split for both indices.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def seedSplit := (arg.R.seq prepareSide).seq illustrate

def copyAllBody : Code :=
  let next := ((arg.L.fork (divideLeft arg.R)).seq .again).fork
    ((arg.L.fork (divideRight arg.R)).seq .again)
  let branch := Code.test (arg.R.R.R.quot (lit 2)) next (lit 0)
  (seedSplit.fork branch).seq (lit 0)

def copyAll := Code.fn copyAllBody

def copyTime (H : Nat) (t : Tuning) : Nat → Nat
  | 0 => sidesTime H t.u (width 0) + 1
  | h+1 => sidesTime H t.u (width (h+1)) + (copyTime H t h + copyTime H t h) + 1

variable {b : Budget} {H s h a i l r : Nat} {t : Tuning} {A : List Nat} {F : V} {p : Code}

theorem seedRun (src : Situated b.cap H t A F) (top : s+width h ≤ width H) (p : Code) :
    ∃ v, Work b p seedSplit (treeArgs H t A.length F s h) v (sidesTime H t.u (width h)) := by
  have both := center_bound s h
  have w := side_work (b := b) src.toSource top p
  have lx : min s A.length ≤ pivot A.length s h := by unfold pivot; omega
  have xr : pivot A.length s h ≤ min (s+width h) A.length := by unfold pivot; omega
  obtain ⟨v,_,run⟩ := illustrateRun (b := b) (Q := False) (p := p) (D := width h) src lx xr
    (by omega) (by unfold pivot; omega) (by unfold pivot; omega) (fun q => q.elim)
  have e := Work.same b p (treeArgs H t A.length F s h)
  exact ⟨_,(e.R.use w).use run⟩

theorem copyAllRun (src : Situated b.cap H t A F) (top : s+width h ≤ width H) (p : Code) :
    Work b p copyAll (treeArgs H t A.length F s h) (.num 0) (copyTime H t h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b copyAllBody (treeArgs H t A.length F s 0)
    have z : Wire b copyAllBody (arg.R.R.R.quot (lit 2)) (treeArgs H t A.length F s 0)
        (.num 0) := w.R.R.R.quot (Work.lit two)
    obtain ⟨v,f⟩ := seedRun (b := b) src top copyAllBody
    exact Work.enter ((f.fork (z.iszero Work.zero)).seq Work.zero)
  | succ h ih =>
    have w := Work.same b copyAllBody (treeArgs H t A.length F s (h+1))
    obtain ⟨l,r⟩ := w.R.subtrees two (Nat.le_trans top (src.room (b := b)))
    have wh := width_next h
    have left := (w.L.fork l).use (ih (by omega)).again
    have right := (w.L.fork r).use (ih (by omega)).again
    have pos := Nat.ne_of_gt (width_pos h)
    obtain ⟨v,f⟩ := seedRun (b := b) src top copyAllBody
    exact Work.enter ((f.fork ((w.R.half two).nz pos (left.fork right))).seq Work.zero)

theorem copiesBelow (src : Situated b.cap H t A F) (top : s+width (h+1) ≤ width H)
    (run : Cached b p copyAll (treeArgs H t A.length F s (h+1))) :
    Cached b arg copyAll (treeArgs H t A.length F s h) ∧
    Cached b arg copyAll (treeArgs H t A.length F (s+width h) h) := by
  have two := src.two (b := b)
  have w := Work.same b copyAllBody (treeArgs H t A.length F s (h+1))
  obtain ⟨l,r⟩ := w.R.subtrees two (Nat.le_trans top (src.room (b := b)))
  have branch := (run.body.before.fork.2.yes (w.R.half two) (Nat.ne_of_gt (width_pos h))).fork
  exact ⟨(branch.1.after (w.L.fork l)).unroll,(branch.2.after (w.L.fork r)).unroll⟩

theorem copiesAt (src : Situated b.cap H t A F) (top : s+width h ≤ width H)
    (run : Cached b arg copyAll (treeArgs H t A.length F s h))
    (al : aligned (width h) s) (lo : s ≤ a) (hi : a+width i ≤ s+width h)
    (aa : aligned (width i) a) :
    Cached b arg copyAll (treeArgs H t A.length F a i) := by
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
    obtain ⟨lh,rh⟩ := copiesBelow src top run
    rcases Nat.lt_or_ge a (s+width h) with left|right
    · exact ih (by omega) lh sl lo (aa.next (onSmaller sl.add small) left) small
    exact ih (by omega) rh sl.add right (by omega) small

def Powers (b : Budget) (H : Nat) :=
  ∀ i, i ≤ H → ∀ p, Wire b p (.fn arityBody) (.num i) (.num (width i))

theorem pickRun (src : Situated b.cap H t A F)
    (ready : Cached b arg populate (treeArgs H t A.length F 0 H))
    (seen : Cached b arg copyAll (treeArgs H t A.length F 0 H))
    (pow : Powers b H) (fast : Shortcuts b H) (lr : l < r) (rr : r ≤ A.length) (a c : Nat) (p : Code) :
    ∃ L X R, L ≤ l ∧ l < X ∧ X ≤ r ∧ r ≤ R ∧ R ≤ A.length ∧ Accessible b H t A F L X R ∧
      Cached b arg illustrate (cutData H t.gear A F L X R) ∧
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
  have copy := copiesAt src (Nat.zero_add _ ▸ Nat.le_refl _ : 0+width H ≤ width H) seen
    (zero_aligned _) (Nat.zero_le _) (by rw [Nat.zero_add]; exact top) hit.aligned
  have e0 := Work.same b copyAllBody (treeArgs H t A.length F
    (baseAt (width i) l) i)
  have key := e0.R.use (side_work (b := b) src.toSource top copyAllBody)
  have noted := (copy.body.before.fork.1.after key).frame arg
  let x := V.pair (treeArgs H t A.length F 0 H) (bounds l r a c)
  have e := Work.same b p x
  have q := (e.L.R.L.L.L.L.L.fork e.R.L).use work
  have f := Work.same b p (V.pair (.num i) x)
  have w := f.L.use (pow i h.stop p)
  have s := prefixRun f.R.R.L.L w (by omega)
  have block := f.R.L.R.L.fork (s.fork w)
  have final := (f.R.L.L.fork (block.use (side_work src.toSource top p))).fork f.R.R
  exact ⟨_,_,_,Nat.le_trans (Nat.min_le_left ..) hit.low,hit.left,hit.right,
    Nat.le_min.mpr ⟨hit.high,rr⟩,Nat.min_le_right ..,hot,noted,q.keep final⟩

end RangeLIS.Report
