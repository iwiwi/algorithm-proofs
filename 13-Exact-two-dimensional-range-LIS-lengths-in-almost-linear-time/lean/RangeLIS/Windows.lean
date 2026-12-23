module

public import RangeLIS.Intervals
public import RangeLIS.Thresholds

@[expose] public section

/-!
On an aligned fragment a lexicographic test detects any excess jump.
The valley property controls both tails of the fragment.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {f g e : Curve} {a b c i j : Nat}

/-- On this interval the first curve gains strictly less than the second
at some point, measured from the left endpoint. -/
def Drop (f g : Curve) (a c : Nat) :=
  ∃ j, a ≤ j ∧ j ≤ c ∧ f j + g a < g j + f a

theorem compareExists (le : a ≤ c) : ∃ v, CompareJumps f g a c v := by
  induction c with
  | zero =>
    exact ⟨_,.flat (by intro i u t; have : i = a := (by omega); rw [this,Nat.add_comm])⟩
  | succ c ih =>
    by_cases ac : a ≤ c
    · obtain ⟨v,w⟩ := ih ac
      cases w with
      | @diff j v l r t ne sg => exact ⟨_,.diff l (by omega) t ne sg⟩
      | flat eq =>
        by_cases ne : f (c+1) + g a = g (c+1) + f a
        · refine ⟨_,.flat ?_⟩
          intro i lo hi
          by_cases last : i = c+1
          · rwa [last]
          exact eq _ lo (by omega)
        by_cases lt : f (c+1) + g a < g (c+1) + f a
        · exact ⟨_,.diff (v := 1) ac (Nat.lt_succ_self _) eq ne (by omega)⟩
        exact ⟨_,.diff (v := 0) ac (Nat.lt_succ_self _) eq ne (by omega)⟩
    exact ⟨_,.flat (by intro i u t; have : i = a := (by omega); rw [this,Nat.add_comm])⟩

theorem lexDrop (hf : Up f) (hg : Up g) (val : Valley 0 f g) (le : a ≤ c) :
    slice f a c < slice g a c ↔ Drop f g a c := by
  obtain ⟨v,u⟩ := compareExists (f := f) (g := g) le
  rw [←flag_less hf hg u]
  constructor
  · intro nz
    cases u with
    | flat => contradiction
    | @diff j s lo hi _ _ sign => exact ⟨j+1,by omega,hi,sign.mp nz⟩
  rintro ⟨j,l,r,lt⟩ eq
  have := u.rightward val eq (Nat.zero_le a) l r
  omega

theorem Drop.before (val : Valley 0 f g) (p : Drop f g a c) (lo : i ≤ a) :
    f a + g i ≤ g a + f i := by
  obtain ⟨j,u,_,lt⟩ := p
  by_cases bad : f i + g a < g i + f a
  · have := val (g a+1) (f a) i a j (by omega) lo u (by omega) (by omega)
    omega
  omega

theorem Drop.extend (val : Valley 0 f g) (p : Drop f g a c) (lo : i ≤ a) :
    Drop f g i c := by
  have m := p.before val lo
  obtain ⟨j,l,r,t⟩ := p
  exact ⟨j,by omega,r,by omega⟩

theorem Drop.change (smaller : Rising 0 f e) (p : Drop f g a c) :
    Drop e g a c := by
  obtain ⟨j,l,r,t⟩ := p
  have := smaller a j (Nat.zero_le _) l
  exact ⟨j,l,r,by omega⟩

theorem Drop.descend (val : Valley 0 f g) (p : Drop f g a c) (lo : i ≤ j) (hi : j ≤ a) :
    f j + g i ≤ g j + f i :=
  (p.extend val hi).before val lo

theorem ascends (val : Valley 0 f g) (p : ¬Drop f g a c)
    (lo : a ≤ i) (ij : i ≤ j) (hi : j ≤ c) :
    f i + g j ≤ g i + f j := by
  have u : f a + g j ≤ g a + f j :=
    Nat.le_of_not_lt (fun t => p ⟨j,by omega,hi,by omega⟩)
  exact val (g j) (f j) a i j (Nat.zero_le _) lo ij u (by omega)

theorem rightRising (S : Strip) {x y z : Nat} (lt : y ≤ z) :
    Rising 0 (S.right x z) (S.right x y) := by
  simpa only [Strip.right,List.nil_append] using padded_rising [] (S.row x) lt

theorem rightValley (S : Strip) {x X : Nat} (row : x ≤ X) (Y y : Nat) :
    Valley 0 (S.right X Y) (S.right x y) := by
  obtain ⟨u,eq⟩ := S.append row
  unfold Strip.right
  rw [eq]
  exact padded_valley u (S.row x) _ _

end RangeLIS.Blocks

/-!
For each aligned boundary use the first column of a common later row
whose winner is strictly to its left. The reflected comparisons are monotone.
-/

namespace RangeLIS.Blocks
open Code

open Fast

structure Game where
  strip : Strip
  H : Nat
  f : Curve
  l : Nat
  r : Nat
  span : l < r
  top : r ≤ width H

namespace Game

def N (C : Game) := width C.H
def P (C : Game) := C.strip.field C.N C.f
def G (C : Game) := C.strip.right
def w (C : Game) (x y : Nat) := leader C.P C.l C.r x y

def scan (C : Game) (X t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let v := C.scan X t n
    if C.w X v < t then v else n+1

def col (C : Game) (X t : Nat) := C.scan X t C.N
def mark (C : Game) (X t : Nat) := C.w X (C.col X t)
def reference (C : Game) (X t : Nat) := C.G X (C.col X t)
def neighbor (C : Game) (X t : Nat) :=
  if C.mark X t < t then C.col X t - 1 else C.col X t
def rightMark (C : Game) (X t : Nat) := C.w X (C.neighbor X t)

def test (C : Game) (x y X a t : Nat) :=
  Drop (C.reference X t) (C.G x y) (C.N-t) (C.N-a)

variable (C : Game) {x X y Y t u a b i j : Nat}

theorem contest : Contest C.P C.l C.r := C.strip.contest _ _ C.span

theorem win (x y : Nat) : Wins (C.P x y) C.l C.r (C.w x y) := C.contest.wins x y

theorem mem (x y : Nat) : InBand C.l C.r (C.w x y) := (C.win x y).mem

theorem mono (le : x ≤ X) (le' : y ≤ Y) : C.w X Y ≤ C.w x y := C.contest.mono le le'

theorem scanFirst (X t n : Nat) :
    First (fun y => C.w X y < t) 0 n (C.scan X t n) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,Nat.le_refl _,fun h => by omega,fun _ _ h => by contradiction⟩
  | succ n ih =>
    have m := ih.stop
    rw [scan]
    by_cases p : C.w X (C.scan X t n) < t
    · rw [ite_eq_left p]
      exact ⟨ih.start,by omega,fun _ => p,ih.skip⟩
    rw [ite_eq_right p]
    refine ⟨Nat.zero_le _,Nat.le_refl _,fun h => by omega,?_⟩
    intro j lo hi
    have e : C.scan X t n = n := Nat.le_antisymm m (Nat.le_of_not_lt (fun l => p (ih.hit l)))
    by_cases lt : j < C.scan X t n
    · exact ih.skip j lo lt
    rw [show j = C.scan X t n by omega]
    exact p

theorem first (X t : Nat) : First (fun y => C.w X y < t) 0 C.N (C.col X t) :=
  C.scanFirst X t C.N

theorem colEq (fst : First (fun y => C.w X y < t) 0 C.N Y) : C.col X t = Y := by
  have v := C.first X t
  by_cases l : C.col X t < Y
  · exact False.elim (fst.skip _ (Nat.zero_le _) l (v.hit (Nat.lt_of_lt_of_le l fst.stop)))
  by_cases r : Y < C.col X t
  · exact False.elim (v.skip _ (Nat.zero_le _) r (fst.hit (Nat.lt_of_lt_of_le r v.stop)))
  omega

theorem colMono (le : t ≤ u) (X : Nat) : C.col X u ≤ C.col X t := by
  have p := C.first X t
  have q := C.first X u
  exact Nat.le_of_not_lt fun l => q.skip _ (Nat.zero_le _) l
    (Nat.lt_of_lt_of_le (p.hit (Nat.lt_of_lt_of_le l q.stop)) le)

theorem markBefore (hy : Y ≤ C.N) (lt : C.w X Y < t) :
    C.w X Y ≤ C.mark X t ∧ C.mark X t < t := by
  have le := Nat.le_of_not_lt (fun k => (C.first X t).skip Y (Nat.zero_le _) k lt)
  refine ⟨C.mono (Nat.le_refl X) le,?_⟩
  by_cases eq : C.col X t = Y
  · unfold mark; rwa [eq]
  exact (C.first X t).hit (by omega)

theorem markAfter (hy : Y ≤ C.N) (le : t ≤ C.w X Y) :
    t ≤ C.rightMark X t ∧ C.rightMark X t ≤ C.w X Y := by
  have s := C.first X t
  unfold rightMark neighbor
  split
  next small =>
    have lt : Y < C.col X t := Nat.lt_of_not_le fun ge =>
      Nat.not_lt.mpr (Nat.le_trans le (C.mono (Nat.le_refl X) ge)) small
    exact ⟨Nat.le_of_not_lt (s.skip _ (Nat.zero_le _) (by omega)),C.mono (Nat.le_refl X) (by omega)⟩
  next big =>
    have lower := Nat.le_of_not_lt big
    have m : C.N ≤ C.col X t := Nat.le_of_not_lt (fun lt => big (s.hit lt))
    exact ⟨lower,C.mono (Nat.le_refl X) (Nat.le_trans hy m)⟩

theorem lex (row : x ≤ X) (le : a ≤ t) (y : Nat) :
    slice (C.reference X t) (C.N-t) (C.N-a) < slice (C.G x y) (C.N-t) (C.N-a) ↔
      C.test x y X a t :=
  lexDrop (padded_up _ _) (padded_up _ _) (rightValley C.strip row (C.col X t) y) (by omega)

theorem testMono (row : x ≤ X) (le : t ≤ u) (hit : C.test x y X a t) :
    C.test x y X a u :=
  (Drop.change (rightRising C.strip (C.colMono le X)) hit).extend
    (rightValley C.strip row (C.col X u) y) (by omega)

/-- If the test is false, nobody in the fragment before the mark
can defeat the mark. The mark must be inside this fragment. -/
theorem testFalse (row : x ≤ X) (no : ¬C.test x y X a t)
    (base : a ≤ C.w x y) (last : C.mark X t < t) : C.mark X t ≤ C.w x y := by
  apply Nat.le_of_not_lt
  intro bad
  have old := C.win X (C.col X t)
  have now := C.win x y
  have u := old.tie _ now.mem bad
  have v := now.best _ old.mem
  have l : C.N-t ≤ C.N-1-C.mark X t := by omega
  have m : C.N-1-C.mark X t ≤ C.N-1-C.w x y := by omega
  have r : C.N-1-C.w x y ≤ C.N-a := by omega
  have step := ascends (rightValley C.strip row (C.col X t) y) no l m r
  change C.P X (C.col X t) (C.w x y) < C.P X (C.col X t) (C.mark X t) at u
  change C.P x y (C.mark X t) ≤ C.P x y (C.w x y) at v
  unfold P Strip.field priority reward at u v
  omega

theorem testTrue (row : x ≤ X) (yes : C.test x y X a t)
    (first : t ≤ C.rightMark X t) : C.w x y ≤ C.rightMark X t := by
  apply Nat.le_of_not_lt
  intro bad
  have old := C.win X (C.neighbor X t)
  have now := C.win x y
  have u := old.best _ now.mem
  have v := now.tie _ old.mem bad
  have t1 : C.neighbor X t ≤ C.col X t := by unfold neighbor; split <;> omega
  have d := Drop.change (rightRising C.strip t1) yes
  have l : C.N-1-C.w x y ≤ C.N-1-C.rightMark X t := by omega
  have r : C.N-1-C.rightMark X t ≤ C.N-t := by omega
  have step := d.descend (rightValley C.strip row (C.neighbor X t) y) l r
  change C.P X (C.neighbor X t) (C.w x y) ≤ C.P X (C.neighbor X t) (C.rightMark X t) at u
  change C.P x y (C.rightMark X t) < C.P x y (C.w x y) at v
  unfold P Strip.field priority reward at u v
  omega

end Game

end RangeLIS.Blocks

/-!
The active terminal containing the true winner survives on a common later row.
An aligned comparison confines the winner to one block or a neighboring terminal.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {D x y X Y a b t u l r p i j k z : Nat} {C : Game}

/-- Two indices lie on the same side of every terminal boundary. -/
def Twin (D i j : Nat) := ∀ t, aligned D t → (i < t ↔ j < t)

theorem Twin.refl (D i : Nat) : Twin D i i := fun _ _ => Iff.rfl

theorem Twin.symm (v : Twin D i j) : Twin D j i := fun t h => (v t h).symm

theorem Twin.trans (v : Twin D i j) (w : Twin D j k) :
    Twin D i k := fun t h => (v t h).trans (w _ h)

theorem Twin.floor (v : Twin D i j) (at' : aligned D t) (l : t ≤ i) :
    t ≤ j := Nat.le_of_not_lt fun bad => Nat.not_lt.mpr l ((v _ at').mpr bad)

theorem Twin.between (v : Twin D i j) (l : i ≤ k) (r : k ≤ j) : Twin D i k := by
  intro t h
  have := v t h
  omega

theorem Twin.interval (a0 : aligned D a) (inB : InBand a (a+D) i) :
    Twin D i a := by
  intro t at'
  obtain ⟨j,rfl⟩ := a0
  obtain ⟨k,rfl⟩ := at'
  obtain ⟨l,r⟩ := inB
  by_cases kk : k ≤ j
  · have := Nat.mul_le_mul_right D kk; omega
  · have v := Nat.mul_le_mul_right D (show j+1 ≤ k by omega)
    rw [Nat.succ_mul] at v; omega

def Common (C : Game) (D x y X : Nat) :=
  x ≤ X ∧ ∃ Y ≤ C.N, Twin D (C.w x y) (C.w X Y)

theorem Common.left (cg : Common C D x y X) (al : aligned D a) (at' : aligned D t)
    (lo : a ≤ C.w x y) (hi : C.w x y < t) :
    a ≤ C.mark X t ∧ C.mark X t < t ∧
      (C.mark X t ≤ C.w x y → Twin D (C.w x y) (C.mark X t)) := by
  obtain ⟨_,Y,b,w⟩ := cg
  obtain ⟨le,lt⟩ := C.markBefore b ((w _ at').mp hi)
  exact ⟨Nat.le_trans (w.floor al lo) le,lt,fun m => w.trans (w.symm.between le m)⟩

theorem Common.right (cg : Common C D x y X) (at' : aligned D t)
    (lo : t ≤ C.w x y) (yes : C.test x y X a t) :
    Twin D (C.w x y) (C.rightMark X t) := by
  obtain ⟨row,Y,b,w⟩ := cg
  obtain ⟨l,r⟩ := C.markAfter b (w.floor at' lo)
  exact w.between (C.testTrue row yes l) r

def Pending (C : Game) (D x y a b p : Nat) :=
  InBand C.l C.r p ∧
    ((C.w x y < a ∧ Twin D (C.w x y) p) ∨ InBand a b (C.w x y))

def Endpoints (C : Game) (D x y i j : Nat) :=
  InBand C.l C.r i ∧ InBand C.l C.r j ∧
    (Twin D (C.w x y) i ∨ Twin D (C.w x y) j)

inductive Result (C : Game) (D x y a b : Nat) : V → Prop
  | done {i j : Nat} : Endpoints C D x y i j → Result C D x y a b (.pair (.num i) (.num j))
  | keep {p : Nat} : Pending C D x y a b p → Result C D x y a b (.num p)

def trimLeft (a t p L sign : Nat) : V :=
  if L < a then .num p
  else if L < t then
    if sign = 0 then .num L else .pair (.num p) (.num L)
  else .num p

def trimRight (t u b p M R sign : Nat) : V :=
  if u < b then
    if M < t then .pair (.num p) (.num R)
    else if M < u then
      if sign = 0 then .pair (.num M) (.num R) else .num p
    else .pair (.num p) (.num R)
  else .num p

theorem shrinkLeft (cg : Common C D x y X) (al : aligned D a) (at' : aligned D t)
    (win : Pending C D x y a b p) (le : a ≤ t)
    (no : a < t → ¬C.test x y X a t) (d : Aims i (C.mark X t) (C.w x y)) :
    Result C D x y t b (trimLeft a t p (C.mark X t) i) := by
  have valid : InBand C.l C.r (C.mark X t) := C.mem _ _
  have bound : C.w x y < b ∨ C.w x y < t := by
    rcases win.2 with ⟨l,_⟩|⟨_,l⟩ <;> omega
  have old : ¬InBand a t (C.mark X t) → Pending C D x y t b p := by
    intro fails
    refine ⟨win.1,?_⟩
    rcases win.2 with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨by omega,r⟩
    · right
      refine ⟨Nat.le_of_not_lt ?_,r⟩
      intro u
      obtain ⟨h,q,_⟩ := cg.left al at' l u
      exact fails ⟨h,q⟩
  unfold trimLeft
  split
  next low => exact .keep (old fun h => Nat.not_lt.mpr h.1 low)
  next low =>
    split
    next high =>
      have inside : a ≤ C.w x y → C.w x y < t →
          Twin D (C.w x y) (C.mark X t) := by
        intro lo hi
        exact (cg.left al at' lo hi).2.2 (C.testFalse cg.1 (no (by omega)) lo high)
      split
      next s =>
        have good := d.2 s
        apply Result.keep
        refine ⟨valid,?_⟩
        by_cases w : C.w x y < t
        · exact .inl ⟨w,inside (by omega) w⟩
        exact .inr ⟨by omega,by omega⟩
      next s =>
        apply Result.done
        refine ⟨win.1,valid,?_⟩
        have good := d.1 s
        rcases win.2 with ⟨_,v⟩|⟨l,_⟩
        · exact .inl v
        · exact .inr (inside l (by omega))
    next high => exact .keep (old fun h => high h.2)

theorem shrinkRight (cg : Common C D x y X) (at' : aligned D t) (au : aligned D u)
    (win : Pending C D x y t b p) (le : u ≤ b)
    (yes : u < b → C.test x y X a u) (d : Aims i (C.mark X u) (C.w x y)) :
    Result C D x y t u (trimRight t u b p (C.mark X u) (C.rightMark X u) i) := by
  have valid : InBand C.l C.r (C.mark X u) := C.mem _ _
  have validR : InBand C.l C.r (C.rightMark X u) := C.mem _ _
  unfold trimRight
  split
  next room =>
    have later := fun hi => cg.right au hi (yes room)
    have early : ¬InBand t u (C.mark X u) → Endpoints C D x y p (C.rightMark X u) := by
      intro fails
      refine ⟨win.1,validR,?_⟩
      rcases win.2 with ⟨_,w⟩|⟨l,r⟩
      · exact .inl w
      right
      apply later
      apply Nat.le_of_not_lt
      intro z
      obtain ⟨h,q,_⟩ := cg.left at' au l z
      exact fails ⟨h,q⟩
    split
    next small => exact .done (early fun h => Nat.not_lt.mpr h.1 small)
    next small =>
      split
      next high =>
        split
        next s =>
          apply Result.done
          refine ⟨valid,validR,?_⟩
          have g := d.2 s
          by_cases lt : C.w x y < u
          · exact .inl ((cg.left at' au (by omega) lt).2.2 g)
          exact .inr (later (by omega))
        next s =>
          apply Result.keep
          refine ⟨win.1,?_⟩
          have g := d.1 s
          rcases win.2 with w|⟨l,r⟩
          · exact .inl w
          exact .inr ⟨l,by omega⟩
      next high => exact .done (early fun h => high h.2)
  next room => rw [show u = b by omega]; exact .keep win

variable {B : Budget} {F A T U P L M R I : Code} {w : V}

def leftChoice (a t p L i : Code) :=
  Code.test (L.less a) p (.test (L.less t) (.test i (p.fork L) L) p)

def rightChoice (t u b p M R i : Code) :=
  let both := p.fork R
  Code.test (u.less b)
    (.test (M.less t) both (.test (M.less u) (.test i p (M.fork R)) both)) p

theorem leftChoiceRun (wa : Wire B F A w (.num a)) (wt : Wire B F T w (.num t))
    (wp : Wire B F P w (.num p)) (wl : Wire B F L w (.num l)) (wi : Wire B F I w (.num i)) :
    Wire B F (leftChoice A T P L I) w (trimLeft a t p l i) := by
  unfold trimLeft
  split
  next h => exact wl.lt wa h wp
  next h =>
    apply wl.ge wa (by omega)
    split
    next e =>
      apply wl.lt wt e
      split
      next s => exact wi.no s wl
      next s => exact wi.nz s (wp.fork wl)
    next e => exact wl.ge wt (by omega) wp

theorem rightChoiceRun {W : Code} (wt : Wire B F T w (.num t)) (wu : Wire B F U w (.num u))
    (wb : Wire B F W w (.num b)) (wp : Wire B F P w (.num p)) (wm : Wire B F M w (.num l))
    (wr : Wire B F R w (.num r)) (wi : Wire B F I w (.num i)) :
    Wire B F (rightChoice T U W P M R I) w (trimRight t u b p l r i) := by
  unfold trimRight
  split
  next h =>
    apply wu.lt wb h
    split
    next e => exact wm.lt wt e (wp.fork wr)
    next e =>
      apply wm.ge wt (by omega)
      split
      next f =>
        apply wm.lt wu f
        split
        next s => exact wi.no s (wm.fork wr)
        next s => exact wi.nz s wp
      next f => exact wm.ge wu (by omega) (wp.fork wr)
  next h => exact wu.ge wb (by omega) wp

end RangeLIS.Blocks

/-!
Geometry of a search window. Clamp unused coordinates to the last subinterval,
so the same comparison table works on the final partial window.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {C : Game} {e D a z i j k t h w H : Nat}

theorem width_join (lo : w ≤ h) : width (h-w)*width w = width h := by
  unfold width; rw [←Nat.pow_add,Nat.sub_add_cancel lo]

theorem width_div (lo : w ≤ h) : width h / width w = width (h-w) := by
  conv => lhs; rw [←width_join lo]
  rw [Nat.mul_div_cancel _ (width_pos w)]

theorem onSmaller (al : aligned (width h) a) (low : w ≤ h) : aligned (width w) a := by
  obtain ⟨i,rfl⟩ := al
  exact ⟨i*width (h-w),by rw [Nat.mul_assoc,width_join low]⟩

theorem alignOffset (al : aligned D a) (i : Nat) : aligned D (a+i*D) := by
  obtain ⟨j,rfl⟩ := al
  exact ⟨j+i,Nat.add_mul j i D⟩

theorem heightOf (le : width h ≤ width H) : h ≤ H :=
  Nat.le_of_not_lt fun bad => Nat.not_lt.mpr le (width_lt bad)

theorem alignedRoot (low : h ≤ H) : aligned (width h) (width H) := ⟨_,width_join low⟩

def branchHeight (h e D : Nat) := max e (h-D)
def choices (h w : Nat) := width (h-w)
def skip (h w i : Nat) := min i (choices h w - 1)*width w
def boundary (a h w i : Nat) := a + skip h w i

theorem branch_width (h e D : Nat) :
    max (width h / width D) (width e) = width (branchHeight h e D) := by
  have p := width_pos e
  have s := stepDiv h D
  unfold step at s
  unfold branchHeight
  by_cases u : e ≤ h-D
  · have := width_mono u
    rw [Nat.max_eq_right u]
    omega
  have l := Nat.le_of_not_le u
  have := width_mono l
  rw [Nat.max_eq_left l]
  omega

theorem skip_bound (le : w ≤ h) (i : Nat) : skip h w i + width w ≤ width h := by
  have v := width_pos (h-w)
  have k := Nat.mul_le_mul_right (width w) (show min i (choices h w-1)+1 ≤ width (h-w) by
    unfold choices; omega)
  rw [Nat.succ_mul,width_join le] at k
  exact k

theorem skip_mono (h w : Nat) (le : i ≤ j) : skip h w i ≤ skip h w j :=
  Nat.mul_le_mul_right _ (by omega : min i (choices h w-1) ≤ min j (choices h w-1))

theorem skip_zero (h w : Nat) : skip h w 0 = 0 := by simp [skip]

theorem skip_next (le : w ≤ h) (inside : skip h w i + width w < width h) :
    i+1 < choices h w ∧ skip h w (i+1) = skip h w i + width w := by
  have p : 0 < choices h w := width_pos _
  have l : i < choices h w - 1 := by
    by_cases low : i < choices h w - 1
    · exact low
    have eq : (choices h w-1+1)*width w = width h := by
      rw [Nat.sub_add_cancel p]; exact width_join le
    rw [Nat.succ_mul] at eq
    unfold skip at inside
    rw [Nat.min_eq_right (Nat.le_of_not_lt low)] at inside
    omega
  refine ⟨by omega,?_⟩
  unfold skip
  rw [Nat.min_eq_left (by omega : i+1 ≤ choices h w-1),Nat.min_eq_left (by omega : i ≤ choices h w-1),
    Nat.succ_mul]

structure Window (C : Game) (e a h : Nat) : Prop where
  base : C.l ≤ a
  stop : a+width h ≤ C.r
  align : aligned (width h) a
  floor : e ≤ h

theorem Window.top (s : Window C e a h) : a+width h ≤ C.N := Nat.le_trans s.stop C.top

theorem Window.height (s : Window C e a h) : h ≤ C.H :=
  heightOf (Nat.le_trans (Nat.le_add_left _ a) s.top)

theorem Window.child (s : Window C e a h) (floor : e ≤ w) (le : w ≤ h) (i : Nat) :
    Window C e (boundary a h w i) w := by
  have z := skip_bound le i
  have l := s.base
  have r := s.stop
  unfold boundary
  exact ⟨by omega,by omega,alignOffset (onSmaller s.align le) _,floor⟩

theorem Window.back (s : Window C e a h) :
    aligned (width h) (C.N-(a+width h)) :=
  s.align.add.minus (alignedRoot s.height)

theorem Window.edges (s : Window C e a h) :
    aligned (width e) a ∧ aligned (width e) (a+width h) :=
  ⟨onSmaller s.align s.floor,onSmaller s.align.add s.floor⟩

def wordToken (dim : h ≤ H) (w i : Nat) (f : Curve) (hf : Up f) (side : Nat) : Token H :=
  ⟨h,width h - skip h w i,f,side,dim,Nat.sub_le _ _,hf⟩

def queryPanel (dim : h ≤ H) (w : Nat) (f : Curve) (hf : Up f) : Panel H :=
  fun i => wordToken dim w i f hf 0

def guidePanel (C : Game) (dim : h ≤ C.H) (a w X : Nat) : Panel C.H :=
  fun i =>
    let R := C.reference X (boundary a h w i)
    wordToken dim w i (shifted R (C.N-(a+width h))) (shifted_up (padded_up _ _) _) 1

def queryPart (C : Game) (a h x y : Nat) :=
  shifted (C.G x y) (C.N-(a+width h))

theorem shiftedJumps (f : Curve) (s c n : Nat) :
    jumps (shifted f s) c n = jumps f (s+c) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [jumps,jumps,ih]
    rfl

theorem word_letters (top : a+width h ≤ H) (le : w ≤ h) {G : Nat}
    (dim : h ≤ G) (f : Curve) (hf : Up f) (i d : Nat) :
    (wordToken dim w i (shifted f (H-(a+width h))) (shifted_up hf _) d).letters =
      slice f (H-boundary a h w i) (H-a) := by
  have k := skip_bound le i
  simp only [Token.letters,wordToken,slice,shiftedJumps,boundary]
  congr 1 <;> omega

variable {x X y u m d : Nat}

theorem thresholdExists {Q : Nat → Prop} (n : Nat) (pos : 0 < n)
    (mono : ∀ i j, i ≤ j → Q i → Q j) :
    ∃ u, u < n ∧ ∀ i, 0 < i → i < n → (u < i ↔ Q i) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases p : 0 < n
    · by_cases k : Q n
      · obtain ⟨u,lt,v⟩ := ih p
        refine ⟨u,by omega,?_⟩
        intro i ip hi
        by_cases z : i < n
        · exact v i ip z
        rw [show i = n by omega]
        exact iff_of_true lt k
      exact ⟨n,Nat.lt_succ_self _,fun i _ hi =>
        iff_of_false (by omega) (fun v => k (mono _ _ (by omega) v))⟩
    exact ⟨0,by omega,fun i l r => by omega⟩

def Brackets (C : Game) (x y X a h w u : Nat) :=
  (a < boundary a h w u → ¬C.test x y X a (boundary a h w u)) ∧
  (boundary a h w u + width w < a+width h →
    C.test x y X a (boundary a h w u + width w))

theorem windowThreshold (s : Window C e a h) (row : x ≤ X) (y : Nat)
    (le : w ≤ h) (room : h-w ≤ D) (m d : Nat) {g : Curve} (hg : Up g)
    (same : tab h 0 g = tab h 0 (queryPart C a h x y)) :
    let l := guidePanel C s.height a w X
    let r := queryPanel s.height w g hg
    l ≠ r ∧ ∃ u, u < width D ∧ Threshold (panels C.H D m d) l r u ∧ Brackets C x y X a h w u := by
  intro l r
  let Q := fun i => C.test x y X a (boundary a h w i)
  have mono : ∀ i j, i ≤ j → Q i → Q j := by
    intro i j ij hit
    exact C.testMono row (Nat.add_le_add_left (skip_mono h w ij) a) hit
  obtain ⟨u,lt,q⟩ := thresholdExists _ (width_pos D) mono
  refine ⟨fun eq => ?_,u,lt,?_,?_,?_⟩
  · have no : (l 0).side = (r 0).side := congrArg (fun z => (z 0).side) eq
    exact Nat.one_ne_zero no
  · intro i ip hi
    have test := C.lex row (show a ≤ boundary a h w i from Nat.le_add_right ..) y
    have sameG := (same_tab hg (shifted_up (padded_up _ _) _)).mp same
    have z : (r i).letters = slice (C.G x y) (C.N-boundary a h w i) (C.N-a) := by
      rw [←word_letters s.top le s.height (C.G x y) (padded_up _ _) i 0]
      apply (jumps_eq ..).mpr
      intro j lo z
      change j < (r i).start + (width h - (r i).start) at z
      exact (jumps_eq ..).mp sameG _ (Nat.zero_le _) (by omega)
    have a' : (l i).letters = slice (C.reference X (boundary a h w i))
        (C.N-boundary a h w i) (C.N-a) :=
      word_letters s.top le s.height _ (padded_up _ _) i 1
    have cut : (l i).letters < (r i).letters ↔ u < i := by
      rw [z,a',test]; exact (q i ip hi).symm
    by_cases yes : u < i
    · exact .inl ⟨yes,(Token.tie (x := l i) (y := r i) rfl rfl).mpr (.inl (cut.mpr yes))⟩
    right
    refine ⟨by omega,(Token.tie (x := r i) (y := l i) rfl rfl).mpr ?_⟩
    by_cases rev : (r i).letters < (l i).letters
    · exact .inl rev
    exact .inr ⟨List.le_antisymm (List.not_lt.mp (mt cut.mp yes)) (List.not_lt.mp rev),
      Nat.zero_lt_succ _⟩
  · intro left
    have pos : 0 < u := by
      by_cases m : u = 0
      · simp [boundary,m,skip_zero] at left
      omega
    exact mt (q u pos lt).mpr (Nat.lt_irrefl _)
  · intro last
    obtain ⟨v,k⟩ := skip_next (i := u) le (by unfold boundary at last; omega)
    have lt' := Nat.lt_of_lt_of_le v (width_mono room)
    have yes := (q _ (Nat.succ_pos _) lt').mp (Nat.lt_succ_self _)
    unfold Q boundary at yes
    rw [k,←Nat.add_assoc] at yes
    exact yes

end RangeLIS.Blocks

/-!
Aligned descent in one group. Two exact directions suffice at a window.
At termination the two sites identify the only subproblems to evaluate.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {C : Game} {x X y D e a h w t u p i j z k : Nat}
  {b : Budget} {v : V} {f lookup : Code}

def frame (C : Game) (X t w i j : Nat) :=
  V.pair (.pair (.num t) (.num (width w)))
    (.pair (.pair (.num (C.mark X t)) (.num i))
      (.pair (.num (C.mark X (t+width w))) (.pair (.num (C.rightMark X (t+width w))) (.num j))))

def windowArgs (v : V) (e a h : Nat) :=
  V.pair v (.pair (.num (width e)) (.pair (.num a) (.num (width h))))

def cursor (v : V) (e a h p : Nat) :=
  V.pair (.num p) (windowArgs v e a h)

def decision (C : Game) (X v : Nat) (ctx : V) (e a h t w i j : Nat) :=
  V.pair (frame C X t w i j) (cursor ctx e a h v)

def pickLeft :=
  leftChoice arg.R.R.R.R.L arg.L.L.L arg.R.L arg.L.R.L.L arg.L.R.L.R

def pickRight :=
  let top := arg.R.R.R.R.R
  let low := arg.R.L.L
  let data := arg.R.L.R.R
  rightChoice low.L (low.L.plus low.R) (top.L.plus top.R) arg.L data.L data.R.L data.R.R

def choose := pickLeft.keep (.test arg.L.tag arg.L pickRight)

theorem chooseRun (cap : C.N ≤ b.cap) (same : Common C (width e) x y X)
    (s : Window C e a h) (new : Window C e t w)
    (past : Pending C (width e) x y a (a+width h) p)
    (start : a ≤ t) (last : t+width w ≤ a+width h)
    (no : a < t → ¬C.test x y X a t)
    (yes : t+width w < a+width h → C.test x y X a (t+width w))
    (low : Aims i (C.mark X t) (C.w x y)) (high : Aims j (C.mark X (t+width w)) (C.w x y))
    (v : V) (f : Code) :
    ∃ q, Result C (width e) x y t (t+width w) q ∧
      Wire b f choose (decision C X p v e a h t w i j) q := by
  let input := decision C X p v e a h t w i j
  have l := Work.same b f input
  have stage := leftChoiceRun l.R.R.R.R.L l.L.L.L l.R.L l.L.R.L.L l.L.R.L.R
  have out := shrinkLeft same s.edges.1 new.edges.1 past start no low
  generalize eq : trimLeft a t p (C.mark X t) i = q at out stage
  cases out with
  | @done m r z =>
    have a := Work.same b f (V.pair (.pair (.num m) (.num r)) input)
    exact ⟨_,.done z,stage.keep (a.L.node a.L)⟩
  | @keep m z =>
    have a := Work.same b f (V.pair (.num m) input)
    have top := a.R.R.R.R.R
    have small := a.R.L.L
    have data := a.R.L.R.R
    have cut := small.L.plus small.R (Nat.le_trans new.top cap)
    have limit := top.L.plus top.R (Nat.le_trans s.top cap)
    have st := rightChoiceRun small.L cut limit a.L data.L data.R.L data.R.R
    exact ⟨_,shrinkRight same new.edges.1 new.edges.2 z last yes high,stage.keep (a.L.atom st)⟩

def Frames (b : Budget) (lookup : Code) (C : Game) (D e x y X : Nat) (v : V) (z : Nat) :=
  ∀ a h, Window C e a h → e < h → ∀ f,
    let w := branchHeight h e D
    ∃ u i j, Brackets C x y X a h w u ∧
      Aims i (C.mark X (boundary a h w u)) (C.w x y) ∧
      Aims j (C.mark X (boundary a h w u+width w)) (C.w x y) ∧
      Work b f lookup (windowArgs v e a h) (frame C X (boundary a h w u) w i j) z

def zoomBody (lookup : Code) :=
  let stop := arg.L.fork arg.R.R.R.L
  let out := (arg.L.fork (arg.R.R.R.L.fork (arg.R.R.R.R.L.fork arg.R.L.L))).seq .again
  let go := choose.keep (.test arg.L.tag arg.L out)
  let get := arg.R.seq lookup
  Code.test (arg.R.R.L.less arg.R.R.R.R) (get.keep go) stop

def zoom (lookup : Code) := Code.fn (zoomBody lookup)
def zoomCost (z k : Nat) := (z+1)*k+1

theorem finishWindow (s : Window C e a e) (past : Pending C (width e) x y a (a+width e) p) :
    Endpoints C (width e) x y p a := by
  have l := s.base
  have u := s.stop
  have r := width_pos e
  refine ⟨past.1,⟨l,by omega⟩,?_⟩
  rcases past.2 with ⟨_,old⟩|now
  · exact .inl old
  exact .inr (Twin.interval s.align now)

theorem zoomRun {k h a p : Nat} (cap : C.N ≤ b.cap) (same : Common C (width e) x y X)
    (frames : Frames b lookup C D e x y X v z)
    (s : Window C e a h) (past : Pending C (width e) x y a (a+width h) p)
    (fuel : h-e ≤ k*D) (f : Code) :
    ∃ i j, Endpoints C (width e) x y i j ∧
      Work b f (zoom lookup) (cursor v e a h p) (.pair (.num i) (.num j)) (zoomCost z k) := by
  have src := Work.same b (zoomBody lookup) (cursor v e a h p)
  by_cases done : h = e
  · subst h
    exact ⟨_,_,finishWindow s past,
      Work.weaken (Work.enter (src.R.R.L.ge src.R.R.R.R (Nat.le_refl _) (src.L.fork src.R.R.R.L)))
        (by unfold zoomCost; omega)⟩
  have small : e < h := Nat.lt_of_le_of_ne s.floor (Ne.symm done)
  cases k with
  | zero => rw [Nat.zero_mul] at fuel; omega
  | succ k =>
    let w := branchHeight h e D
    obtain ⟨u,i,j,br,low,high,entry⟩ := frames a h s small (zoomBody lookup)
    let t := boundary a h w u
    have le : w ≤ h := by unfold w branchHeight; omega
    have fl : e ≤ w := Nat.le_max_left _ _
    have child : Window C e t w := s.child fl le u
    have atLeft : a ≤ t := Nat.le_add_right ..
    have atRight : t+width w ≤ a+width h := by
      unfold t boundary
      have := skip_bound le u
      omega
    obtain ⟨q,valid,dec⟩ := chooseRun cap same s child past atLeft atRight br.1 br.2 low high v
      (zoomBody lookup)
    have first := src.R.use entry
    cases valid with
    | @done m n endpts =>
      have l := Work.same b (zoomBody lookup)
        (V.pair (.pair (.num m) (.num n)) (decision C X p v e a h t w i j))
      refine ⟨_,_,endpts,Work.weaken
        (Work.enter (src.R.R.L.lt src.R.R.R.R (width_lt small)
          (first.keep (dec.keep (l.L.node l.L))))) ?_⟩
      unfold zoomCost; rw [Nat.mul_succ]; omega
    | @keep m pending =>
      rw [Nat.succ_mul] at fuel
      have limit : w-e ≤ k*D := by unfold w branchHeight; omega
      obtain ⟨r,n,endpts,call⟩ := zoomRun cap same frames child pending limit f
      have l := Work.same b (zoomBody lookup) (V.pair (.num m) (decision C X p v e a h t w i j))
      have path := l.L.fork (l.R.R.R.L.fork (l.R.R.R.R.L.fork l.R.L.L))
      refine ⟨_,_,endpts,Work.weaken
        (Work.enter (src.R.R.L.lt src.R.R.R.R (width_lt small)
          (first.keep (dec.keep (l.L.atom (path.use call.again)))))) ?_⟩
      unfold zoomCost; rw [Nat.mul_succ _ k]; omega
termination_by k

end RangeLIS.Blocks
