module

public import RangeLIS.Slots

@[expose] public section

/-!
Fast prefix sums and retrieval of an arbitrary aligned subtree by the same
prepared jumps. A partial final digit needs all intermediate widths.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {b : Budget} {H h a u k w i : Nat} {g : Curve} {p : Code}

def jumped (v : V) (h w i : Nat) :=
  V.pair v (.pair (.pair (.num (width h)) (.num (width w))) (.num i))

def JumpsAt (b : Budget) (u h : Nat) (v : V) :=
  ∀ w, h-u ≤ w → w ≤ h → ∀ i, aligned (width w) i → i+width w ≤ width h →
    Cached b arg pull (jumped v h w i) ∧
    Cached b arg readCode (setArgs v i (width h))

def Routed (b : Budget) (H u : Nat) (g : Curve) :=
  ∀ a h, h ≤ H → aligned (width h) a → a+width h ≤ width H →
    JumpsAt b u h (tab h a g)

theorem Routed.root (r : Routed b H u g) : JumpsAt b u H (tab H 0 g) :=
  r 0 H (Nat.le_refl _) (zero_aligned _) (by omega)

theorem Routed.crop (r : Routed b H u g) (low : h ≤ H) (al : aligned (width h) a)
    (top : a+width h ≤ width H) : Routed b h u (shifted g a) := by
  intro i t le l m
  rw [tab_shift]
  have start := onSmaller al le
  obtain ⟨k,rfl⟩ := l
  exact r _ _ (Nat.le_trans le low) (alignOffset start k) (by omega)

theorem shiftedTwice (g : Curve) (a i : Nat) : shifted (shifted g a) i = shifted g (a+i) := by
  funext x; simp only [shifted,Nat.add_assoc]

theorem cropRunAux (two : 2 ≤ b.cap) (le : w ≤ h) (al : aligned (width w) i)
    (top : i+width w ≤ width h) (g : Curve) (p : Code) :
    Work b p pull (jumped (tab h 0 g) h w i) (tab w 0 (shifted g i)) (h-w+1) := by
  have eq : h-(h-w) = w := by omega
  have k : step h (h-w) = width w := by unfold step; rw [eq]
  have w0 := pullRun two (by rw [k]; exact al : aligned (step h (h-w)) i)
    (by rw [k]; exact top) g p
  unfold partArgs scale at w0
  rw [eq,k] at w0
  exact w0

theorem JumpsAt.get (ok : JumpsAt b u h (tab h 0 g)) (two : 2 ≤ b.cap)
    (fromW : h-u ≤ w) (le : w ≤ h) (al : aligned (width w) i) (top : i+width w ≤ width h) (p : Code) :
    Wire b p pull (jumped (tab h 0 g) h w i) (tab w 0 (shifted g i)) :=
  (((ok _ fromW le _ al top).1).result (cropRunAux two le al top g _) rfl).reframe

theorem JumpsAt.read (ok : JumpsAt b u h (tab h 0 g)) (two : 2 ≤ b.cap)
    (up : Up g) (bound : g (width h) ≤ b.cap)
    (al : aligned (step h u) i) (top : i+step h u ≤ width h) (p : Code) :
    Wire b p readCode (setArgs (tab h 0 g) i (width h)) (.num (g i-g 0)) := by
  have h := (ok _ (Nat.le_refl _) (Nat.sub_le _ _) _ al top).2
  have r := read_work (s := 0) two up (by rw [Nat.zero_add]; exact bound)
    (show i ≤ width _ by exact Nat.le_trans (Nat.le_add_right _ _) top) arg
  rw [Nat.zero_add] at r
  exact (h.result r rfl).reframe

def pullJump (v h w i : Code) := (v.fork ((h.fork w).fork i)).seq pull

def cropBody :=
  let word := arg.L.R
  let n := arg.L.L.L
  let u := arg.L.L.R
  let part := digitStep n u
  let goal := arg.R.L
  let x := arg.R.R
  let low := prefixCode x part
  let sub := (part.fork u).fork (pullJump word n part low)
  let go := (sub.fork (goal.fork (x.minus low))).seq .again
  Code.test (goal.less part) go (pullJump word n goal x)

def fastCrop := Code.fn cropBody

theorem fitsInside (al : aligned (width w) i) (row : a < i+width w)
    (le : h ≤ w) (left : aligned (width h) a) : a+width h ≤ i+width w :=
  left.next (onSmaller al.add le) row

theorem fastCropRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (pos : 0 < u) (route : Routed b H u g) : Crops b fastCrop H u g (levelCount H u) := by
  intro a h le al top p
  induction H using Nat.strongRecOn generalizing a g with
  | ind H ih =>
    have e := Work.same b cropBody (cropArg H u h a g)
    have part := digitRun (Nat.le_trans (by decide) two) e.L.L.L e.L.L.R
    by_cases last : H-u ≤ h
    · have w := route.root.get two last le al top cropBody
      have direct := (e.L.R.fork ((e.L.L.L.fork e.R.L).fork e.R.R)).use w
      exact Work.weaken (Work.enter (e.R.L.ge part (width_mono last) direct))
        (Nat.succ_le_succ (Nat.zero_le _))
    have lt : h < H-u := by omega
    have room : u < H := by omega
    let i := baseAt (step H u) a
    have small := Nat.sub_le H u
    have x : a < width H := by have := width_pos h; omega
    have bound := baseFits small x
    obtain ⟨align,lo,hi⟩ := at_bounds (step_pos H u) a
    have m := fitsInside align hi (Nat.le_of_lt lt) al
    have crop := route.crop small align bound
    have r : a-i+width h ≤ width (H-u) := by
      unfold i step at *; omega
    have next := ih (H-u) (by omega) (Nat.le_trans (width_mono small) cap) crop (a-i)
      (Nat.le_of_lt lt) ((onSmaller align (Nat.le_of_lt lt)).minus al) r
    rw [shiftedTwice,Nat.add_sub_of_le lo] at next
    have get := route.root.get two (Nat.le_refl _) small align bound cropBody
    have start := prefixRun e.R.R part (Nat.le_trans (Nat.le_of_lt x) cap)
    have word := (e.L.R.fork ((e.L.L.L.fork part).fork start)).use get
    have sub := (part.fork e.L.L.R).fork word
    have call := (sub.fork (e.R.L.fork (e.R.R.minus start))).use next.again
    rw [←count_fewer pos room]
    exact Work.enter (e.R.L.lt part (width_lt lt) call)

def readInput (H u i : Nat) (g : Curve) :=
  V.pair (scaleInfo H u (surface H g)) (.num i)

def fastReadBody :=
  let n := arg.L.L.L
  let u := arg.L.L.R
  let w := arg.L.R
  let x := arg.R
  let part := digitStep n u
  let a := prefixCode x part
  let pref := fun i => (w.fork (i.fork n)).seq readCode
  let sub := (part.fork u).fork (pullJump w n part a)
  let rest := (sub.fork (x.minus a)).seq .again
  let small := Code.test (u.less n) ((pref a).plus rest) (pref x)
  Code.test (x.less n) small w.L

def fastRead := Code.fn fastReadBody

theorem fastReadRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (pos : 0 < u) (route : Routed b H u g) (up : Up g) (bound : g (width H) ≤ b.cap)
    (le : i ≤ width H) (p : Code) :
    Work b p fastRead (readInput H u i g) (.num (g i-g 0)) (levelCount H u) := by
  induction H using Nat.strongRecOn generalizing i g with
  | ind H ih =>
    have e := Work.same b fastReadBody (readInput H u i g)
    have n := e.L.L.L
    have unit : 1 ≤ levelCount H u := Nat.succ_le_succ (Nat.zero_le _)
    by_cases lt : i < width H
    · by_cases large : u < H
      · have small := Nat.sub_le H u
        have span := baseFits small lt
        let a := baseAt (step H u) i
        obtain ⟨al,l,r⟩ := at_bounds (step_pos H u) i
        have m := route.root.read two up bound al span fastReadBody
        have w := route.root.get two (Nat.le_refl _) small al span fastReadBody
        have part := digitRun (Nat.le_trans (by decide) two) n e.L.L.R
        have start := prefixRun e.R part (Nat.le_trans le cap)
        have pref := (e.L.R.fork (start.fork n)).use m
        have word := (e.L.R.fork ((n.fork part).fork start)).use w
        have sub := (part.fork e.L.L.R).fork word
        have input := sub.fork (e.R.minus start)
        have low : i-a ≤ width (H-u) := by unfold a step at *; omega
        have below : shifted g a (width (H-u)) ≤ b.cap := Nat.le_trans (up _ _ span) bound
        have call := ih (H-u) (by omega) (Nat.le_trans (width_mono small) cap)
          (route.crop small al span) (shifted_up up a) below low
        have out := input.use call.again
        have sum : g a - g 0 + (shifted g a (i-a) - shifted g a 0) = g i - g 0 := by
          have ga := up 0 a (Nat.zero_le _)
          have gi := up _ _ l
          unfold a at *
          simp only [shifted,Nat.add_sub_of_le l,Nat.add_zero]
          omega
        have room : g i - g 0 ≤ b.cap := Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (up _ _ le) bound)
        have total := (pref.sum out (by rw [sum]; exact room)).out (congrArg V.num sum)
        rw [←count_fewer pos large]
        exact Work.weaken (Work.enter (e.R.lt n lt (e.L.L.R.lt n (width_lt large) total))) (by omega)
      have short : H ≤ u := by omega
      have sh : step H u = 1 := by unfold step; rw [Nat.sub_eq_zero_of_le short]; rfl
      have al := aligned.all i sh
      have part := route.root.read two up bound al (by rw [sh]; omega) fastReadBody
      have direct := (e.L.R.fork (e.R.fork n)).use part
      exact Work.weaken (Work.enter (e.R.lt n lt (e.L.L.R.ge n (width_mono short) direct))) unit
    have whole : i = width H := by omega
    subst i
    have w : Wire b fastReadBody arg.L.R (readInput H u (width H) g) (tab H 0 g) := e.L.R
    have size := w.tabMass.out (congrArg V.num (show mass H 0 g = g (width H)-g 0 by
      simp only [mass,Nat.zero_add]))
    exact Work.weaken (Work.enter (e.R.ge n (Nat.le_refl _) size)) unit

end RangeLIS.Blocks

/-!
Prepare all jumps of a complete tree whose destination height is within
one macro digit. Also prepare the prefix sums at the same offsets.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H h w i D u : Nat} {b c : Budget} {g : Curve} {p : Code} {v : V}

theorem normalRead (two : 2 ≤ b.cap) (up : Up g) (bound : mass h 0 g ≤ b.cap)
    (le : i ≤ width h) (p : Code) :
    Work b p readCode (setArgs (tab h 0 g) i (width h)) (.num (g i-g 0)) (h+1) := by
  let f := fun i => g i-g 0
  have fu : Up f := fun a z l => Nat.sub_le_sub_right (up _ _ l) _
  have eq : tab h 0 g = tab h 0 f := by
    apply (same_tab up fu).mpr
    apply (jumps_eq ..).mpr
    intro j l hi
    have a := up 0 j (Nat.zero_le _)
    have z := up j (j+1) (Nat.le_succ _)
    unfold jump f
    omega
  have r := read_work (s := 0) two fu bound le p
  rw [eq]
  exact r.out (by simp [f])

def fillPoint :=
  let size := arg.L.L
  let word := arg.L.R
  let i := arg.R.times size.R
  let first := (word.fork (size.fork i)).seq pull
  let second := (word.fork (i.fork size.L)).seq readCode
  (first.fork second).seq (lit 0)

def markPoint (h w : Nat) (v : V) (i : Nat) := V.pair (scaleInfo h w v) (.num i)
def pointBill (H : Nat) := H+1+(H+1)

theorem pointBound (low : w ≤ h) (small : i < choices h w) :
    i*width w + width w ≤ width h := by
  have m := Nat.mul_le_mul_right (width w) (show i+1 ≤ width (h-w) from small)
  rwa [Nat.succ_mul,width_join low] at m

theorem fillPointRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H) (low : w ≤ h)
    (small : i < choices h w) (x : StripWord h (width H)) (p : Code) :
    Work b p fillPoint (markPoint h w x.name i) (.num 0) (pointBill H) := by
  have span := pointBound low small
  have a := Work.same b p (markPoint h w x.name i)
  have top := Nat.le_trans (width_mono dim) cap
  have idx := a.R.times a.L.L.R (show i*width w ≤ b.cap by omega)
  have l := (a.L.R.fork (a.L.L.fork idx)).use (cropRunAux two low ⟨i,rfl⟩ span x.curve p)
  have r := (a.L.R.fork (idx.fork a.L.L.L)).use
    (normalRead two x.mono (Nat.le_trans x.bound cap) (by omega : i*width w ≤ width h) p)
  exact Work.weaken ((l.fork r).seq Work.zero) (by unfold pointBill; omega)

theorem fillPointCached (cap : width H ≤ b.cap) (dim : h ≤ H) (low : w ≤ h)
    (small : i < choices h w) (hot : Cached b p fillPoint (markPoint h w v i)) :
    Cached b arg pull (jumped v h w (i*width w)) ∧
    Cached b arg readCode (setArgs v (i*width w) (width h)) := by
  have span := pointBound low small
  have top := Nat.le_trans (width_mono dim) cap
  have a := Work.same b p (markPoint h w v i)
  have idx := a.R.times a.L.L.R (show i*width w ≤ b.cap by omega)
  obtain ⟨first,second⟩ := hot.before.fork
  exact ⟨(first.after (a.L.R.fork (a.L.L.fork idx))).frame _,
    (second.after (a.L.R.fork (idx.fork a.L.L.L))).frame _⟩

def wordJob (D u h : Nat) (v : V) :=
  V.pair (.pair (.num (width D)) (.num (width u))) (.pair (.num (width h)) v)

def fillArg (D u h w : Nat) (v : V) := V.pair (wordJob D u h v) (.num (width w))

def jobScale := (arg.L.R.L.fork arg.R).fork arg.L.R.R

def fillScale :=
  let many := arg.L.R.L.quot arg.R
  let run := (jobScale.fork many).seq (eachCode fillPoint)
  Code.test (arg.L.L.R.less many) (lit 0) run

def fillBill (H u : Nat) := width u*(pointBill H+1)+1

theorem fillScaleRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (low : w ≤ h) (x : StripWord h (width H)) (D u : Nat) (p : Code) :
    Work b p fillScale (fillArg D u h w x.name) (.num 0) (fillBill H u) := by
  have r := Work.same b p (fillArg D u h w x.name)
  have many := (r.L.R.L.quot r.R).out (congrArg V.num (width_div low))
  by_cases small : h-w ≤ u
  · have k := (r.L.R.L.fork r.R).fork r.L.R.R
    have sub := each_work (cfg := scaleInfo h w x.name) (worker := fillPoint) (m := choices h w)
      (Nat.le_trans (by decide) two) (fun i hi => ⟨_,fillPointRun two cap dim low hi x _⟩) p
    exact r.L.L.R.ge many (width_mono small) (((k.fork many).use sub).weaken
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (width_mono small))))
  exact r.L.L.R.lt many (width_lt (Nat.lt_of_not_le small)) (Work.zero.weaken (Nat.zero_le _))

theorem fillScaleCached (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (low : w ≤ h) (fromW : h-u ≤ w) (al : aligned (width w) i) (top : i+width w ≤ width h)
    (hot : Cached b p fillScale (fillArg D u h w v)) :
    Cached b arg pull (jumped v h w i) ∧ Cached b arg readCode (setArgs v i (width h)) := by
  have r := Work.same b p (fillArg D u h w v)
  have many := (r.L.R.L.quot r.R).out (congrArg V.num (width_div low))
  have k := (r.L.R.L.fork r.R).fork r.L.R.R
  have sub := (hot.ge r.L.L.R many (width_mono (by omega : h-w ≤ u))).after (k.fork many)
  obtain ⟨j,rfl⟩ := al
  have hi : j < choices h w := by
    have e : (j+1)*width w ≤ width (h-w)*width w := by rw [Nat.succ_mul,width_join low]; exact top
    exact Nat.le_of_mul_le_mul_right e (width_pos _)
  exact fillPointCached cap dim low hi (cached_each one sub j hi)

end RangeLIS.Blocks

/-!
Enumerate every query panel and warm every local jump on a representative.
Only tree handles, sizes and offsets are used by these calls.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H h w i u D : Nat} {b : Budget} {p : Code} {g : Curve} {v : V}

def postcards (dim : h ≤ H) (x : StripWord h (width H)) : Nat → List (Panel H)
  | 0 => [queryPanel dim 0 x.curve x.mono]
  | i+1 => queryPanel dim (i+1) x.curve x.mono :: postcards dim x i

theorem postLength (dim : h ≤ H) (x : StripWord h (width H)) (i : Nat) :
    (postcards dim x i).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [postcards,List.length_cons,ih]

theorem postMem (dim : h ≤ H) (x : StripWord h (width H)) (le : w ≤ i) :
    queryPanel dim w x.curve x.mono ∈ postcards dim x i := by
  induction i with
  | zero => have : w = 0 := by omega
            subst w; exact List.mem_cons_self ..
  | succ i ih =>
    rw [postcards]
    by_cases hit : w = i+1
    · subst w; exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (ih (by omega))

def memoCard := (jobScale.fork arg.L.L.L).seq rightPanel

def postBody :=
  let next := (arg.L.fork (arg.R.quot (lit 2))).seq .again
  let rest := Code.test (arg.R.minus (lit 1)) next (lit 0)
  let now := (fillScale.fork memoCard).seq arg.R
  now.fork rest

def post := Code.fn postBody
def postBill (H D u i : Nat) := (fillBill H u+enumCost (width D) 0+1)*(i+1)

theorem postRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (le : i ≤ h) (x : StripWord h (width H)) (D u : Nat) (p : Code) :
    Work b p post (fillArg D u h i x.name) (line (panelName (width D)) (postcards dim x i))
      (postBill H D u i) := by
  have one : 1 ≤ b.cap := Nat.le_trans (by decide) two
  induction i with
  | zero =>
    have r := Work.same b postBody (fillArg D u h 0 x.name)
    have a := (r.L.R.L.fork r.R).fork r.L.R.R
    have f := fillScaleRun two cap dim le x D u postBody
    have g := (a.fork r.L.L.L).use (queryPanelRun dim x.curve x.mono cap one le D postBody)
    have s := Work.same b postBody
      (V.pair (.num 0) (panelName (width D) (queryPanel dim 0 x.curve x.mono)))
    exact Work.weaken (Work.enter (((f.fork g).seq s.R).fork
      ((r.R.minus (Work.lit one)).iszero Work.zero))) (by unfold postBill; rw [Nat.mul_one]; omega)
  | succ i ih =>
    have r := Work.same b postBody (fillArg D u h (i+1) x.name)
    have a := (r.L.R.L.fork r.R).fork r.L.R.R
    have f := fillScaleRun two cap dim le x D u postBody
    have g := (a.fork r.L.L.L).use (queryPanelRun dim x.curve x.mono cap one le D postBody)
    have s := Work.same b postBody
      (V.pair (.num 0) (panelName (width D) (queryPanel dim (i+1) x.curve x.mono)))
    have previous := (r.R.quot (Work.lit two)).out (congrArg V.num (width_half i))
    have next := (r.L.fork previous).use (ih (by omega)).again
    have nz : width (i+1)-1 ≠ 0 := by rw [width_next]; have := width_pos i; omega
    exact Work.weaken (Work.enter (((f.fork g).seq s.R).fork
      ((r.R.minus (Work.lit one)).nz nz next))) (by unfold postBill; rw [Nat.mul_succ _ (i+1)]; omega)

theorem postCached (two : 2 ≤ b.cap) (le : w ≤ i)
    (hot : Cached b p post (fillArg D u h i v)) :
    Cached b postBody fillScale (fillArg D u h w v) ∧
      Cached b postBody rightPanel (panelArg D h w v) := by
  have one : 1 ≤ b.cap := Nat.le_trans (by decide) two
  induction i generalizing p with
  | zero =>
    have : w = 0 := by omega
    subst w
    have r := Work.same b postBody (fillArg D u h 0 v)
    have z := hot.body.fork.1.before.fork
    exact ⟨z.1,z.2.after (((r.L.R.L.fork r.R).fork r.L.R.R).fork r.L.L.L)⟩
  | succ i ih =>
    have r := Work.same b postBody (fillArg D u h (i+1) v)
    by_cases hit : w = i+1
    · subst w
      have z := hot.body.fork.1.before.fork
      exact ⟨z.1,z.2.after (((r.L.R.L.fork r.R).fork r.L.R.R).fork r.L.L.L)⟩
    have previous := (r.R.quot (Work.lit two)).out (congrArg V.num (width_half i))
    have nz : width (i+1)-1 ≠ 0 := by rw [width_next]; have := width_pos i; omega
    have y := hot.body.fork.2.yes (r.R.minus (Work.lit one)) nz
    exact ih (by omega) (y.after (r.L.fork previous)).unroll

def posted (dim : h ≤ H) (x : StripWord h (width H)) := postcards dim x h

def postWorker :=
  let cfg := arg.L
  let x := arg.R
  ((cfg.L.fork (cfg.R.fork x)).fork cfg.R).seq post

def postAll := gather postWorker
def routesCfg (D u h : Nat) := V.pair (.pair (.num (width D)) (.num (width u))) (.num (width h))

theorem postAllRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (xs : List (StripWord h (width H))) (D u : Nat) (p : Code) :
    Work b p postAll (.pair (routesCfg D u h) (line StripWord.name xs))
      (line (panelName (width D)) (xs.flatMap (posted dim)))
      (gatherCost xs.length (postBill H D u h) (h+1)) := by
  apply gatherRun (g := posted dim)
  · intro x _; exact Nat.le_of_eq (postLength ..)
  intro x _
  have e := Work.same b (Fast.gatherBody postWorker) (V.pair (routesCfg D u h) x.name)
  exact ((e.L.L.fork (e.L.R.fork e.R)).fork e.L.R).use
    (postRun two cap dim (Nat.le_refl _) x D u _)

def RootPanel (b : Budget) (H D h : Nat) (ys : List (Panel H)) (g : Curve) :=
  ∀ w, ∀ dim : h ≤ H, w ≤ h → ∀ up : Up g,
    let G := queryPanel dim w g up
    HasPanel H D ys G ∧ ∀ p, Wire b p rightPanel (panelR D h w g) (panelName (width D) G)

theorem postAllCached {xs : List (StripWord h (width H))}
    (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (hot : Cached b p postAll (.pair (routesCfg D u h) (line StripWord.name xs)))
    (m : Represents xs g) :
    JumpsAt b u h (tab h 0 g) ∧ RootPanel b H D h (xs.flatMap (posted dim)) g := by
  have one : 1 ≤ b.cap := Nat.le_trans (by decide) two
  obtain ⟨x,hx,eq⟩ := m
  have e := Work.same b (Fast.gatherBody postWorker) (V.pair (routesCfg D u h) x.name)
  have all : Cached b (Fast.gatherBody postWorker) post (fillArg D u h h x.name) :=
    (gatherCached hot hx).after (((e.L.L.fork (e.L.R.fork e.R)).fork e.L.R))
  constructor
  · rw [←eq]
    intro w fromW le i al l
    exact fillScaleCached one cap dim le fromW al l (postCached two le all).1
  intro w _ le up
  have saved := (postCached two le all).2
  have first := queryPanelRun dim x.curve x.mono cap one le D postBody
  have second := queryPanelRun dim g up cap one le D postBody
  unfold panelR at second
  rw [←eq] at second
  have same := first.unique second
  refine ⟨⟨_,List.mem_flatMap.mpr ⟨x,hx,postMem dim x le⟩,same⟩,?_⟩
  unfold panelR; rw [←eq]
  exact fun _ => (saved.result second rfl).reframe

end RangeLIS.Blocks

/-!
Eliminate duplicate cropped trees at every height before expanding them.
The number surviving is bounded by the stock of actual handles.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H h i a n t u D : Nat} {b c : Budget} {p : Code}
  {U : List V} {g : Curve} {xs ys : List (StripWord h (width H))}
  {ps qs : List (Panel H)}

def Annotated (b : Budget) (H D u h : Nat) (ps : List (Panel H)) (g : Curve) :=
  ∀ a i, i ≤ h → aligned (width i) a → a+width i ≤ width h →
    JumpsAt b u i (tab i a g) ∧ RootPanel b H D i ps (shifted g a)

theorem Annotated.finish (r : Annotated b H D u H ps g) :
    Routed b H u g ∧ StoredWords b H D ps g := by
  refine ⟨fun a h l al t => (r a h l al t).1,?_⟩
  intro a h w dim le al t up
  exact (r _ _ dim al t).2 w dim le (shifted_up up _)

theorem rootMore (s : RootPanel b H D h ps g) (sub : ps ⊆ qs) :
    RootPanel b H D h qs g := by
  intro w l low up
  obtain ⟨m,v⟩ := s _ l low up
  exact ⟨growPanels sub _ m,v⟩

theorem lifted (s : JumpsAt b u h (tab h 0 g) ∧ RootPanel b H D h ps g)
    (hi : h ≤ i) (top : a+width i ≤ width h) :
    JumpsAt b u i (tab i a g) ∧ RootPanel b H D i ps (shifted g a) := by
  have l : i = h := Nat.le_antisymm (heightOf (by omega)) hi
  subst i
  have : a = 0 := by omega
  subst a
  rw [show shifted g 0 = g by funext j; simp [shifted]]
  exact s

theorem descendAnnotated (two : 2 ≤ b.cap)
    {xs : List (StripWord (h+1) (width H))}
    (here : JumpsAt b u (h+1) (tab (h+1) 0 g) ∧ RootPanel b H D (h+1) ps g)
    (rep : Represents xs g)
    (next : ∀ f, Represents (offspring 1 xs) f → Annotated b H D u h qs f) :
    Annotated b H D u (h+1) (ps++qs) g := by
  intro a i le al top
  by_cases big : h+1 ≤ i
  · obtain ⟨j,r⟩ := lifted here big top
    exact ⟨j,rootMore r (List.subset_append_left ..)⟩
  have small : i ≤ h := by omega
  let k := baseAt (width h) a
  have l : a < width (h+1) := by have := width_pos i; omega
  have low := baseFits (Nat.le_succ h) l
  obtain ⟨ok,ge,lt⟩ := at_bounds (width_pos h) a
  have hold := rep.childOf (u := 1) two ok low
  have r := fitsInside ok lt small al
  have loc : a-k+width i ≤ width h := by unfold k; omega
  obtain ⟨j,x⟩ := next _ hold (a-k) i small ((onSmaller ok small).minus al) loc
  rw [tab_shift,Nat.add_sub_of_le ge] at j
  rw [shiftedTwice,Nat.add_sub_of_le ge] at x
  exact ⟨j,rootMore x (List.subset_append_right ..)⟩

theorem smallChildren (room : (U.length+2)*2 ≤ n)
    (kept : ∀ x ∈ xs, Kept U h x.name) (s : Sorted (orderKeys h (width H) 0 (width h)) xs ys) :
    (offspring 1 ys).length ≤ n := by
  have k := s.sorted.count (stock U h) StripWord.name (fun x y => (nameKey x y).mp)
    (fun _ hy => (kept _ (s.subset hy)).mem)
  simp only [stock,List.length_cons] at k
  exact Nat.le_trans (offspringSize ..) (Nat.le_trans
    (Nat.mul_le_mul k (width_mono (Nat.min_le_right h 1))) room)

def wordArgs (D u h : Nat) (x : V) :=
  V.pair (.pair (routesCfg D u h) (.num h)) x

def byTree :=
  let size := arg.L.L.R
  let ctx := (lit 0).fork (arg.L.R.fork (size.fork size))
  (ctx.fork arg.R).seq (sortCode orderCmp)

def nextTrees :=
  let cfg := arg.R.L.L
  let size := cfg.R.quot (lit 2)
  let kids := ((cfg.R.fork size).fork arg.L).seq grow
  let next := (cfg.L.fork size).fork (arg.R.L.R.minus (lit 1))
  next.fork kids

def recordTrees := (arg.R.L.L.fork arg.L).seq postAll

def libraryBody :=
  let lower := Code.test arg.R.L.R (nextTrees.seq .again) (lit 0)
  byTree.keep ((recordTrees.fork lower).seq joinCode)

def library := Code.fn libraryBody

def postLimit (H D u n : Nat) := gatherCost n (postBill H D u H) (H+1)

def levelLimit (H D u n t : Nat) :=
  sortSteps (orderTime H) n t + postLimit H D u n + growSteps n H 1 + n*(H+1)+2

def libraryBill (H D u n t h : Nat) := levelLimit H D u n t * (h+1)
def panelLimit (H n h : Nat) := n*(H+1)*(h+1)

theorem byTreeRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (sz : xs.length ≤ n) (lim : n ≤ width t) (D u : Nat) (p : Code) :
    ∃ ys, Sorted (orderKeys h (width H) 0 (width h)) xs ys ∧
      Work b p byTree (wordArgs D u h (line StripWord.name xs)) (line StripWord.name ys)
        (sortSteps (orderTime h) xs.length t) := by
  obtain ⟨ys,s,r⟩ := sortRun (canOrder (Nat.zero_le _) (Nat.le_refl _) two cap)
    (Nat.le_trans sz lim) p
  have e := Work.same b p (wordArgs D u h (line StripWord.name xs))
  have ctx := Work.zero.fork (e.L.R.fork (e.L.L.R.fork e.L.L.R))
  exact ⟨ys,s,(ctx.fork e.R).use r⟩

def afterSort {H h : Nat} (D u : Nat) (xs ys : List (StripWord h (width H))) :=
  V.pair (line StripWord.name ys) (wordArgs D u h (line StripWord.name xs))

theorem nextTreesRun {xs ys : List (StripWord (h+1) (width H))} (two : 2 ≤ b.cap)
    (cap : width H ≤ b.cap) (le : h+1 ≤ H) (D u : Nat) (p : Code) :
    Work b p nextTrees (afterSort D u xs ys)
      (wordArgs D u h (line StripWord.name (offspring 1 ys))) (growSteps ys.length (h+1) 1) := by
  have e := Work.same b p (afterSort D u xs ys)
  have cfg := e.R.L.L
  have size := (cfg.R.quot (Work.lit two)).out (congrArg V.num (width_half h))
  have kids := ((cfg.R.fork size).fork e.L).use (growRun two (Nat.le_trans (width_mono le) cap) ys 1 p)
  have keys := (cfg.L.fork size).fork (e.R.L.R.minus (Work.lit (Nat.le_trans (by decide : 1 ≤ 2) two)))
  exact Work.weaken (keys.fork kids) (by omega)

theorem postLe (le : h ≤ H) (sz : ys.length ≤ n) :
    gatherCost ys.length (postBill H D u h) (h+1) ≤ postLimit H D u n := by
  unfold postLimit gatherCost postBill
  repeat' first | exact Nat.le_refl _ | exact le | exact sz | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem postedBound (dim : h ≤ H) (sz : ys.length ≤ n) :
    (ys.flatMap (posted dim)).length ≤ n*(H+1) := by
  refine Nat.le_trans (flatBound (k := h+1) ?_) (Nat.mul_le_mul sz (Nat.succ_le_succ dim))
  intro y _
  exact Nat.le_of_eq (postLength ..)

theorem libraryRun {S : Nat} (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (le : h ≤ H)
    (sz : xs.length ≤ S) (lim : S ≤ width t) (room : (U.length+2)*2 ≤ S)
    (kept : ∀ x ∈ xs, Kept U h x.name) (D u : Nat) :
    ∃ ps, ps.length ≤ panelLimit H S h ∧
      Work b arg library (wordArgs D u h (line StripWord.name xs)) (line (panelName (width D)) ps)
        (libraryBill H D u S t h) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c arg library (wordArgs D u h (line StripWord.name xs)) →
        ∀ g, Represents xs g → Annotated c H D u h ps g := by
  induction h with
  | zero =>
    obtain ⟨ys,s,r⟩ := byTreeRun two cap sz lim D u libraryBody
    have short := Nat.le_trans s.size sz
    let ps := ys.flatMap (posted le)
    have a := Work.same b libraryBody (afterSort D u xs ys)
    have w := (a.R.L.L.fork a.L).use (postAllRun two cap le ys D u libraryBody)
    have z := joinRun (b := b) (panelName (width D)) ps [] libraryBody
    rw [List.append_nil] at z
    have len := postedBound le short
    refine ⟨ps,by simpa [panelLimit,ps] using len,
      Work.weaken (Work.enter (r.keep ((w.fork (a.R.L.R.iszero Work.zero)).seq z))) ?_,?_⟩
    · have i := sortMono (t := t) le sz
      have j := postLe (D := D) (u := u) le short
      unfold libraryBill levelLimit
      rw [Nat.mul_one]
      unfold ps; omega
    intro c eq hot g m x i bound al top
    have cached := (recover hot.body (r.fork (Work.same ..)) eq).before.fork.1
    have root := postAllCached (by rw [eq]; exact two) (by rw [eq]; exact cap) le
      (recover cached (a.R.L.L.fork a.L) eq) (m.retain s)
    exact lifted root (Nat.zero_le i) top
  | succ h ih =>
    obtain ⟨ys,s,r⟩ := byTreeRun two cap sz lim D u libraryBody
    have short := Nat.le_trans s.size sz
    let ps := ys.flatMap (posted le)
    have len := postedBound le short
    have a := Work.same b libraryBody (afterSort D u xs ys)
    have w := (a.R.L.L.fork a.L).use (postAllRun two cap le ys D u libraryBody)
    have kids := nextTreesRun (xs := xs) (ys := ys) two cap le D u libraryBody
    obtain ⟨qs,limit,sub,use⟩ := ih (xs := offspring 1 ys) (by omega) (smallChildren room kept s)
      (preserves (fun x m => kept x (s.subset m)) 1)
    have rest := kids.seq sub.again
    have join := joinRun (b := b) (panelName (width D)) ps qs libraryBody
    refine ⟨ps++qs,?_,Work.weaken (Work.enter (r.keep ((w.fork
      (a.R.L.R.nz (Nat.succ_ne_zero _) rest)).seq join))) ?_,?_⟩
    · rw [List.length_append,panelLimit,Nat.mul_succ _ (h+1)]
      unfold panelLimit at limit
      unfold ps; omega
    · have i := sortMono (t := t) le sz
      have j := postLe (D := D) (u := u) le short
      have a := growMono (u := 1) le short
      unfold libraryBill levelLimit
      rw [Nat.mul_succ _ (h+1)]
      unfold ps; omega
    intro c eq hot g m
    obtain ⟨cur,below⟩ := (recover hot.body (r.fork (Work.same ..)) eq).before.fork
    have hp : 2 ≤ c.cap := eq.symm ▸ two
    have root := postAllCached hp (by rw [eq]; exact cap) le
      (recover cur (a.R.L.L.fork a.L) eq) (m.retain s)
    have e := Work.same c libraryBody (afterSort D u xs ys)
    have next := recover (below.yes e.R.L.R (Nat.succ_ne_zero _)) kids eq
    exact descendAnnotated hp root (m.retain s) (use c eq next.unroll)

end RangeLIS.Blocks
