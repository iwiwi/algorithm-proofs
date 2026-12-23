module

public import RangeLIS.Intervals

@[expose] public section

/-!
Collecting distinct profiles at successive heights and building all rank tables.
-/

namespace RangeLIS.Fast
open Code

variable {b : Budget} {h u d a c i j t : Nat} {x : V} {f : Curve}

theorem aligned.minus (l : aligned d a) (r : aligned d c) :
    aligned d (c-a) := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := r
  exact ⟨_,Nat.sub_mul j i d⟩

theorem scale_diff (h u : Nat) : step (h+1) (u+1) = step h u := by
  unfold step
  rw [Nat.succ_sub_succ]

theorem pullAbs (hp : 2 ≤ b.cap) (al : aligned (step h u) i) (top : i+step h u ≤ width h)
    (f : Curve) (s : Nat) (p : Code) :
    Work b p pull (partArgs (tab h s f) h u i) (tab (h-u) (s+i) f) (u+1) := by
  induction u generalizing h s i with
  | zero =>
    have t := Work.same b pullBody (partArgs (tab h s f) h 0 i)
    have e : i = 0 := by simp only [step,Nat.sub_zero] at top; omega
    rw [show s+i=s by omega,Nat.sub_zero]
    exact Work.enter (t.R.L.R.ge t.R.L.L (Nat.le_refl _) t.L)
  | succ u ih =>
    cases h with
    | zero =>
      have t := Work.same b pullBody (partArgs (tab 0 s f) 0 (u+1) i)
      have e : i = 0 := by simpa [step] using top
      rw [show s+i=s by omega,Nat.zero_sub]
      exact (Work.enter (t.R.L.R.ge t.R.L.L (by simp [step]) t.L)).weaken (by omega)
    | succ h =>
      rw [scale_diff] at al top
      rw [width_next] at top
      have D : step (h+1) (u+1) < width (h+1) :=
        Nat.lt_of_le_of_lt (width_mono (by omega : h+1-(u+1) ≤ h))
          (by rw [width_next]; have := width_pos h; omega)
      let y := partArgs (tab (h+1) s f) (h+1) (u+1) i
      have t := Work.same b pullBody y
      have m := (t.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half h))
      have a := m.fork (t.R.L.R.out (congrArg V.num (scale_diff h u)))
      rw [Nat.succ_sub_succ]
      apply Work.enter
      apply t.R.L.R.lt t.R.L.L D
      by_cases lt : i < width h
      · have z := ih al (al.next (end_aligned ..) lt) s
        exact t.R.R.lt m lt ((t.L.R.L.fork (a.fork t.R.R)).use z.again)
      · have k : width h ≤ i := by omega
        have z := ih ((end_aligned ..).minus al) (by omega) (s+width h)
        rw [show s+i=s+width h+(i-width h) by omega]
        exact t.R.R.ge m k ((t.L.R.R.fork (a.fork (t.R.R.minus m))).use z.again)

theorem pullRun (hp : 2 ≤ b.cap) (al : aligned (step h u) i) (top : i+step h u ≤ width h)
    (f : Curve) (p : Code) :
    Work b p pull (partArgs (tab h 0 f) h u i) (tab (h-u) 0 (shifted f i)) (u+1) := by
  rw [tab_shift,Nat.add_zero]
  simpa only [Nat.zero_add] using pullAbs hp al top f 0 p

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def squareBody (p : Code) : Code := (arg.fork arg.L.R).seq (eachCode p)
def square (p : Code) := eachCode (squareBody p)
def squareSteps (w t : Nat) := w*(w*(t+1)+1+1)+1

variable {b c : Budget} {h u m d M i j a r n t w : Nat} {x y z : V}
  {p q : Code} {xs : List (StripWord h M)}

theorem squareRun (one : 1 ≤ b.cap)
    (run : ∀ i, i < w → ∀ j, j < w → ∃ y, Work b (eachBody p) p
      (.pair (.pair (.pair x (.num w)) (.num i)) (.num j)) y t)
    (q : Code) :
    Work b q (square p) (.pair (.pair x (.num w)) (.num w)) (.num 0) (squareSteps w t) := by
  apply each_work one
  intro i hi
  have e := Work.same b (eachBody (squareBody p)) (.pair (.pair x (.num w)) (.num i))
  exact ⟨_,(e.fork e.L.R).use (each_work one (run i hi) _)⟩

theorem squareCached (one : 1 ≤ b.cap)
    (run : Cached b q (square p) (.pair (.pair x (.num w)) (.num w))) (hi : i < w) (hj : j < w) :
    Cached b (eachBody p) p (.pair (.pair (.pair x (.num w)) (.num i)) (.num j)) := by
  have e := Work.same b (eachBody (squareBody p)) (.pair (.pair x (.num w)) (.num i))
  exact cached_each one ((cached_each one run i hi).after (e.fork e.L.R)) j hj

def oneGrid : Code :=
  let U := arg.L.L.L.R
  let S := arg.L.L.L.L
  let a := arg.L.R.times S.R
  let r := arg.R.times S.R
  let cmp := a.fork (U.L.fork (r.fork S.L))
  .test (arg.R.less arg.L.R) (lit 0)
    (((cmp.fork U.R.L).fork U.R.R).seq (rankSetup orderCmp))

def initGrid : Code :=
  let a := (arg.L.L.quot arg.L.R).plus (lit 1)
  ((arg.fork a).fork a).seq (square oneGrid)

def gridWidth (h u : Nat) := width (min h u)+1
def gridArg (h u m d : Nat) (w : V) := V.pair (scale h u) (page h m d w)

abbrev gridOne (h u m d : Nat) (w : V) (i j : Nat) :=
  V.pair (.pair (.pair (gridArg h u m d w) (.num (gridWidth h u))) (.num i)) (.num j)

theorem gridStart (one : 1 ≤ b.cap) (cap : width h + 1 ≤ b.cap) (u m d : Nat) (w : V) (p : Code) :
    let a := (arg.L.L.quot arg.L.R).plus (lit 1)
    let x := gridArg h u m d w
    let n := gridWidth h u
    Wire b p ((arg.fork a).fork a) x (.pair (.pair x (.num n)) (.num n)) := by
  have e := Work.same b p (gridArg h u m d w)
  have quot : width h / step h u = width (min h u) :=
    by rw [← step_full h u, Nat.mul_div_cancel _ (step_pos ..)]
  have hi := width_mono (Nat.min_le_left h u)
  have a := ((e.L.L.quot e.L.R).out (congrArg V.num quot)).plus (Work.lit one) (by omega)
  exact (e.fork a).fork a

theorem gridIdx (v : i < gridWidth h u) : i*step h u ≤ width h := by
  have z := Nat.mul_le_mul_right (step h u) (show i ≤ width (min h u) from Nat.le_of_lt_succ v)
  rwa [step_full] at z

theorem gridIndex (v : a ≤ width h) (ad : aligned (step h u) a) :
    ∃ i, i < gridWidth h u ∧ i*step h u = a := by
  obtain ⟨k,rfl⟩ := ad
  refine ⟨k,Nat.lt_succ_of_le ?_,rfl⟩
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans v (Nat.le_of_eq (step_full h u).symm)) (step_pos ..)

structure CanBuild (b : Budget) (h u M m d t : Nat) (xs : List (StripWord h M)) : Prop where
  hp : 2 ≤ b.cap
  cap : width h+1 ≤ b.cap
  letters : M ≤ b.cap
  size : xs.length ≤ width t
  fits : xs.length ≤ m^d
  ne : xs ≠ []
  pos : 0 < m
  mc : m ≤ b.cap
  dc : d ≤ b.cap

def gridSteps (h u n d t : Nat) := squareSteps (gridWidth h u) (rankSteps n (orderTime h) d t)

theorem gridRun (ok : CanBuild b h u M m d t xs) (p : Code) :
    Work b p initGrid (gridArg h u m d (line StripWord.name xs)) (.num 0)
      (gridSteps h u xs.length d t) := by
  have hp := ok.hp
  have one : 1 ≤ b.cap := by omega
  apply (gridStart one ok.cap u m d _ _).use
  apply squareRun one
  intro i hi j hj
  have e := Work.same b (eachBody oneGrid) (gridOne h u m d (line StripWord.name xs) i j)
  by_cases lt : j < i
  · exact ⟨_,(e.R.lt e.L.R lt Work.zero).weaken (Nat.zero_le _)⟩
  have le : i ≤ j := by omega
  have hi' := gridIdx hi
  have hj' := gridIdx hj
  have a := e.L.R.times e.L.L.L.L.R (Nat.le_trans hi' (Nat.le_of_succ_le ok.cap))
  have r := e.R.times e.L.L.L.L.R (Nat.le_trans hj' (Nat.le_of_succ_le ok.cap))
  have U := e.L.L.L.R
  have v := a.fork (U.L.fork (r.fork e.L.L.L.L.L))
  have ord := canOrder (Nat.mul_le_mul_right (step h u) le) hj' hp ok.letters
  obtain ⟨z,k,_⟩ := rankSetupRun ord ok.size ok.fits ok.ne ok.pos ok.mc ok.dc (eachBody oneGrid)
  exact ⟨z,e.R.ge e.L.R le (((v.fork U.R.L).fork U.R.R).use k)⟩

theorem directGrid (ok : CanBuild b h u M m d t xs) (eq : c.cap = b.cap)
    (hot : Cached c p initGrid (gridArg h u m d (line StripWord.name xs)))
    {x y : StripWord h M} (hx : x ∈ xs) (hy : y ∈ xs) :
    Direct c u d h (page h m d (line StripWord.name xs)) x.curve y.curve := by
  have hp : 2 ≤ c.cap := eq.symm ▸ ok.hp
  have cap : width h+1 ≤ c.cap := eq.symm ▸ ok.cap
  have one : 1 ≤ c.cap := by omega
  apply rankWork hp (eq.symm ▸ ok.letters) ok.pos hx hy
  intro a r lo hi aa ar
  obtain ⟨i,hi',rfl⟩ := gridIndex (Nat.le_trans lo hi) aa
  obtain ⟨j,hj',rfl⟩ := gridIndex hi ar
  have le : i ≤ j := Nat.le_of_mul_le_mul_right lo (step_pos ..)
  have grid := hot.after (gridStart one cap u m d _ _)
  have call := squareCached one grid hi' hj'
  have e := Work.same c (eachBody oneGrid) (gridOne h u m d (line StripWord.name xs) i j)
  have a := e.L.R.times e.L.L.L.L.R (Nat.le_trans (Nat.le_trans lo hi) (Nat.le_of_succ_le cap))
  have r := e.R.times e.L.L.L.L.R (Nat.le_trans hi (Nat.le_of_succ_le cap))
  have U := e.L.L.L.R
  have v := a.fork (U.L.fork (r.fork e.L.L.L.L.L))
  have data := (call.ge e.R e.L.R le).after ((v.fork U.R.L).fork U.R.R)
  have ord := canOrder lo hi ok.hp ok.letters
  obtain ⟨z,k,s⟩ := rankSetupRun ord ok.size ok.fits ok.ne ok.pos ok.mc ok.dc (eachBody oneGrid)
  exact ⟨z,s c eq data,fun q => (data.result k eq).reframe⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Routines for explicit lists. The proofs use mathematical sequences
as invariants. All traversal, concatenation and copying are charged. -/

def joinBody : Code :=
  .test arg.L.tag (arg.L.L.fork ((arg.L.R.fork arg.R).seq .again)) arg.R

def joinCode := Code.fn joinBody

def gatherBody (job : Code) : Code :=
  let now := (arg.L.fork arg.R.L).seq job
  let rest := (arg.L.fork arg.R.R).seq .again
  .test arg.R.tag ((now.fork rest).seq joinCode) (lit 0)

def gather (job : Code) := Code.fn (gatherBody job)
def gatherCost (n j k : Nat) := n*(j+k+2)+1

variable {α β : Type} {e : α → V} {g : α → List β} {z : β → V} {xs : List α}
  {b : Budget} {p q : Code} {v : V} {a : α} {j k : Nat}

theorem joinRun (e : α → V) (xs ys : List α) (p : Code) :
    Work b p joinCode (.pair (line e xs) (line e ys)) (line e (xs++ys)) (xs.length+1) := by
  induction xs with
  | nil => exact Work.enter ((Work.same b joinBody (.pair (.num 0) (line e ys))).L.atom (Work.same ..).R)
  | cons x xs ih =>
    have r := Work.same b joinBody (.pair (line e (x::xs)) (line e ys))
    exact (Work.enter (r.L.node (r.L.L.fork ((r.L.R.fork r.R).use ih.again)))).weaken (by simp)

theorem flatBound (size : ∀ x ∈ xs, (g x).length ≤ k) :
    (xs.flatMap g).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := size _ (List.mem_cons_self ..)
    have t := ih (fun a u => size a (List.mem_cons_of_mem _ u))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem gatherRun (size : ∀ x ∈ xs, (g x).length ≤ k)
    (run : ∀ x ∈ xs, Work b (gatherBody q) q (.pair v (e x)) (line z (g x)) j) (p : Code) :
    Work b p (gather q) (.pair v (line e xs)) (line z (xs.flatMap g)) (gatherCost xs.length j k) := by
  induction xs with
  | nil =>
    have r := Work.same b (gatherBody q) (.pair v (.num 0))
    rw [gatherCost,List.length_nil,Nat.zero_mul]
    exact Work.enter (r.R.atom Work.zero)
  | cons x xs ih =>
    have h := size _ (List.mem_cons_self ..)
    have w := run _ (List.mem_cons_self ..)
    have t := ih (fun a u => size a (List.mem_cons_of_mem _ u))
      (fun a u => run a (List.mem_cons_of_mem _ u))
    have r := Work.same b (gatherBody q) (.pair v (line e (x::xs)))
    have u := (r.L.fork r.R.L).use w
    have s := (r.L.fork r.R.R).use t.again
    rw [List.flatMap_cons]
    exact Work.weaken (Work.enter (r.R.node ((u.fork s).seq (joinRun _ _ _ _))))
      (by unfold gatherCost; rw [List.length_cons,Nat.succ_mul]; omega)

theorem gatherCached (h : Cached b p (gather q) (.pair v (line e xs))) (m : a ∈ xs) :
    Cached b (gatherBody q) q (.pair v (e a)) := by
  induction xs generalizing p with
  | nil => contradiction
  | cons x xs ih =>
    have r := Work.same b (gatherBody q) (.pair v (line e (x::xs)))
    have u := (h.body.node r.R).before.fork
    rcases List.mem_cons.mp m with rfl|t
    · exact u.1.after (r.L.fork r.R.L)
    · exact ih (u.2.after (r.L.fork r.R.R)).unroll t

theorem Strict.count {K : Keys α} (s : Strict K xs) (U : List β) (f : α → β)
    (unique : ∀ x y, f x = f y → K.key x = K.key y) (subset : ∀ x ∈ xs, f x ∈ U) :
    xs.length ≤ U.length := by
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp ?_ s
    intro x y lt eq
    have u := unique x y eq
    rw [u] at lt
    exact List.lt_irrefl _ lt
  rw [←List.length_map (f := f)]
  exact nd.length_le_of_subset (by
    intro y m
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    exact subset x t)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def enumBody (job : Code) : Code :=
  let prev := arg.L.fork (arg.R.minus (lit 1))
  .test arg.R (prev.seq (job.fork .again)) (lit 0)

def enumCode (job : Code) := Code.fn (enumBody job)
def enumCost (n j : Nat) := n*(j+1)+1
def items {α : Type} (g : Nat → α) (n : Nat) := (List.range n).reverse.map g

variable {α : Type} {e : α → V} {g : Nat → α} {b : Budget} {p q : Code} {v : V}
  {a : α} {i j n : Nat}

theorem itemsLength (g : Nat → α) (n : Nat) : (items g n).length = n := by simp [items]

theorem itemsMem : a ∈ items g n ↔ ∃ i, i < n ∧ g i = a := by simp [items]

theorem enumRun (one : 1 ≤ b.cap)
    (run : ∀ i, i < n → Work b (enumBody q) q (.pair v (.num i)) (e (g i)) j) (p : Code) :
    Work b p (enumCode q) (.pair v (.num n)) (line e (items g n)) (enumCost n j) := by
  induction n with
  | zero =>
    have r := Work.same b (enumBody q) (.pair v (.num 0))
    rw [enumCost,Nat.zero_mul]
    exact Work.enter (r.R.iszero Work.zero)
  | succ n ih =>
    have r := Work.same b (enumBody q) (.pair v (.num (n+1)))
    have t := ih fun i hi => run i (by omega)
    have w := run n (Nat.lt_succ_self _)
    have u := r.L.fork (r.R.minus (Work.lit one))
    rw [show items g (n+1) = g n :: items g n by simp [items,List.range_succ]]
    exact (Work.enter (r.R.nz (by omega) (u.use (w.fork t.again)))).weaken
      (by unfold enumCost; rw [Nat.succ_mul]; omega)

theorem enumCached (one : 1 ≤ b.cap) (h : Cached b p (enumCode q) (.pair v (.num n))) (m : i < n) :
    Cached b (enumBody q) q (.pair v (.num i)) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    have r := Work.same b (enumBody q) (.pair v (.num (n+1)))
    have u := r.L.fork (r.R.minus (Work.lit one))
    have calls := ((h.body.yes r.R (Nat.succ_ne_zero _)).after u).fork
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with t|rfl
    · exact ih calls.2.unroll t
    exact calls.1

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! A warehouse counts normalized jump words, ignoring their locations.
At each height the zero word and the all-one word are also available. -/

def stock (U : List V) (h : Nat) := tab h 0 (fun _ => 0) :: tab h 0 id :: U

def Kept (U : List V) : Nat → V → Prop
  | 0, x => x ∈ stock U 0
  | h+1, x => x ∈ stock U (h+1) ∧ Kept U h x.right.left ∧ Kept U h x.right.right

variable {b : Budget} {U W : List V} {P : Pool} {h u d M s i k : Nat}
  {v : V} {f g : Curve}

theorem Kept.mem (t : Kept U h v) : v ∈ stock U h := by
  cases h with
  | zero => exact t
  | succ => exact t.1

theorem Kept.more (t : Kept U h v) (sub : U ⊆ W) : Kept W h v := by
  have m : ∀ j z, z ∈ stock U j → z ∈ stock W j :=
    fun j _ h => (show stock U j ⊆ stock W j from List.cons_subset_cons _ (List.cons_subset_cons _ sub)) h
  induction h generalizing v with
  | zero => exact m _ _ t
  | succ h ih => exact ⟨m _ _ t.1,ih t.2.1,ih t.2.2⟩

theorem Kept.ones (U : List V) (h s : Nat) : Kept U h (tab h s id) := by
  have m : ∀ j s, tab j s id ∈ stock U j :=
    fun j s => by rw [unit_same j s 0]; exact .tail _ (.head _)
  induction h generalizing s with
  | zero => exact m _ _
  | succ h ih => exact ⟨m _ _,ih s,ih (s+width h)⟩

theorem zeroName (hf : Up f) (e : mass h s f = 0) :
    tab h s f = tab h 0 (fun _ => 0) := by
  have e' := tab_shift f h s 0
  rw [Nat.add_zero] at e'
  rw [←e']
  apply tab_jumps (shifted_up hf s) (fun _ _ _ => Nat.le_refl _)
  intro i hi
  have := hf s (s+(0+i)) (by omega)
  have := hf (s+(0+i+1)) (s+width h) (by omega)
  unfold mass at e
  change f (s+(0+i+1)) - f (s+(0+i)) = 0
  omega

theorem heldKept (t : Held P h s f) (hf : Up f) :
    Kept (P.map Label.value) h (tab h s f) := by
  have m : ∀ d k, Mark P d k f → tab d k f ∈ stock (P.map Label.value) d := by
    intro d k a
    by_cases eq : mass d k f = 0
    · rw [zeroName hf eq]; exact .head _
    exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,a eq,rfl⟩))
  induction h generalizing s with
  | zero => exact m _ _ t.root
  | succ h ih => exact ⟨m _ _ t.root,ih t.left,ih t.right⟩

theorem Kept.below (t : Kept U h (tab h s f)) (al : aligned (step h u) i)
    (top : i+step h u ≤ width h) : Kept U (h-u) (tab (h-u) (s+i) f) := by
  induction u generalizing h s i with
  | zero =>
    have z : i = 0 := by simp only [step,Nat.sub_zero] at top; omega
    rwa [z,Nat.add_zero,Nat.sub_zero]
  | succ u ih =>
    cases h with
    | zero =>
      have z : i = 0 := by simpa [step] using top
      rwa [z,Nat.add_zero,Nat.zero_sub]
    | succ h =>
      rw [scale_diff] at al top
      rw [width_next] at top
      rw [Nat.succ_sub_succ]
      by_cases lt : i < width h
      · exact ih t.2.1 al (al.next (end_aligned ..) lt)
      · rw [show s+i=s+width h+(i-width h) by omega]
        exact ih t.2.2 ((end_aligned ..).minus al) (by omega)

def arity (h u : Nat) := width (min h u)
def pos (h u k : Nat) := k*step h u

theorem arityTop (lt : k < arity h u) : pos h u k + step h u ≤ width h := by
  have hi := Nat.mul_le_mul_right (step h u) (show k+1 ≤ width (min h u) from lt)
  rwa [step_full,Nat.succ_mul] at hi

theorem toIndex (al : aligned (step h u) i) (top : i + step h u ≤ width h) :
    ∃ k, k < arity h u ∧ pos h u k = i := by
  obtain ⟨k,rfl⟩ := al
  refine ⟨k,?_,rfl⟩
  apply Nat.le_of_mul_le_mul_right _ (step_pos h u)
  rw [arity,step_full,Nat.succ_mul]
  exact top

theorem massBelow (x : StripWord h M) (top : i+width d ≤ width h) :
    mass d 0 (shifted x.curve i) ≤ M := by
  have := x.mono 0 i (Nat.zero_le _)
  have := x.mono _ _ top
  have := x.bound
  simp only [mass,shifted,Nat.zero_add,Nat.add_zero] at *
  omega

def child (u : Nat) (x : StripWord h M) (k : Nat) : StripWord (h-u) M :=
  if lt : k < arity h u then
    ⟨shifted x.curve (pos h u k),shifted_up x.mono _,massBelow x (arityTop lt)⟩
  else ⟨fun _ => 0,fun _ _ _ => Nat.le_refl _,Nat.zero_le _⟩

theorem childEq (x : StripWord h M) (lt : k < arity h u) :
    (child u x k).curve = shifted x.curve (pos h u k) := by rw [child,dite_eq_left lt]

theorem childKept {x : StripWord h M} (t : Kept U h x.name) (lt : k < arity h u) :
    Kept U (h-u) (child u x k).name := by
  rw [StripWord.name,childEq _ lt,tab_shift,Nat.add_zero]
  have z := Kept.below (f := x.curve) (s := 0) t ⟨k,rfl⟩ (arityTop lt)
  simpa only [Nat.zero_add,pos] using z

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {h u d M k i a c : Nat} {b : Budget} {v y T : V} {p : Code} {f g F G : Curve}
  {x : StripWord h M} {xs ys : List (StripWord h M)}

def children (u : Nat) (x : StripWord h M) := items (child u x) (arity h u)
def offspring (u : Nat) (xs : List (StripWord h M)) := xs.flatMap (children u)

def pullAt : Code :=
  let scale := arg.L.L
  let i := arg.R.times scale.R
  (arg.L.R.fork (scale.fork i)).seq pull

def expand : Code := (arg.fork (arg.L.L.quot arg.L.R)).seq (enumCode pullAt)
def grow := gather expand

def growSteps (n h u : Nat) := gatherCost n (enumCost (arity h u) (u+1)) (arity h u)

theorem childrenLen (x : StripWord h M) (u : Nat) : (children u x).length = arity h u :=
  itemsLength ..

theorem offspringSize (xs : List (StripWord h M)) (u : Nat) :
    (offspring u xs).length ≤ xs.length*arity h u :=
  flatBound (fun _ _ => Nat.le_of_eq (childrenLen ..))

theorem preserves {U : List V} (k : ∀ x ∈ xs, Kept U h x.name) (u : Nat) :
    ∀ y ∈ offspring u xs, Kept U (h-u) y.name := by
  intro y hy
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,hi,rfl⟩ := itemsMem.mp mem
  exact childKept (k x hx) hi

theorem fanout (b : Budget) (h u : Nat) (v : V) (p : Code) :
    Wire b p (arg.fork (arg.L.L.quot arg.L.R)) (.pair (scale h u) v)
      (.pair (.pair (scale h u) v) (.num (arity h u))) := by
  have e := Work.same b p (.pair (scale h u) v)
  have quot : width h / step h u = arity h u :=
    by rw [← step_full h u,Nat.mul_div_cancel _ (step_pos ..)]; rfl
  exact e.fork ((e.L.L.quot e.L.R).out (congrArg V.num quot))

theorem pullAtArgs (cap : width h ≤ b.cap) (lt : k < arity h u) (v : V) (p : Code) :
    Wire b p (arg.L.R.fork (arg.L.L.fork (arg.R.times arg.L.L.R)))
      (.pair (.pair (scale h u) v) (.num k)) (partArgs v h u (pos h u k)) := by
  have r := Work.same b p (V.pair (.pair (scale h u) v) (.num k))
  have t : k*step h u + step h u ≤ width h := arityTop lt
  exact r.L.R.fork (r.L.L.fork (r.R.times r.L.L.R (by omega)))

theorem growRun (hp : 2 ≤ b.cap) (cap : width h ≤ b.cap) (xs : List (StripWord h M)) (u : Nat)
    (p : Code) :
    Work b p grow (.pair (scale h u) (line StripWord.name xs)) (line StripWord.name (offspring u xs))
      (growSteps xs.length h u) := by
  apply gatherRun (fun x _ => Nat.le_of_eq (childrenLen x u))
  intro x _
  apply (fanout b h u x.name _).use
  apply enumRun (by omega)
  intro k lt
  unfold StripWord.name
  rw [childEq _ lt]
  exact (pullAtArgs cap lt _ _).use (pullRun hp ⟨k,rfl⟩ (arityTop lt) x.curve _)

theorem knownChild (hp : 2 ≤ b.cap) (cap : width h ≤ b.cap)
    (hot : Cached b p grow (.pair (scale h u) (line StripWord.name xs)))
    (m : x ∈ xs) (eq : x.name = tab h 0 f) : QuickChild b h u f := by
  have e := (gatherCached hot m).after (fanout b h u _ _)
  rw [eq] at e
  intro i al top q
  obtain ⟨k,lt,rfl⟩ := toIndex al top
  have a := (enumCached (by omega) e lt).after (pullAtArgs cap lt _ _)
  exact (a.result (pullRun hp al top f _) rfl).reframe

theorem compareSame (fg : CompareJumps f g a c v) (l : Alike f F a c) (r : Alike g G a c) :
    CompareJumps F G a c v := by
  have transfer : ∀ t, t ≤ c → Alike f g a t → Alike F G a t := by
    intro t hi eq i ai it
    have := l i ai (by omega)
    have := r i ai (by omega)
    have := eq i ai it
    omega
  cases fg with
  | flat eq => exact .flat (transfer _ (Nat.le_refl _) eq)
  | @diff j k lo hi eq ne sign =>
    have := l (j+1) (by omega) hi
    have := r (j+1) (by omega) hi
    exact .diff lo hi (transfer _ (by omega) eq) (by omega) (by omega)

theorem alikeSlice (hf : Up f) (hF : Up F) (eq : tab h 0 f = tab h 0 F)
    (lo : a ≤ c) (hi : c ≤ width h) : Alike f F a c := by
  have z := (alike_of_tab hf hF eq).restrict (Nat.zero_le a) (by omega)
  exact fun i l u => z i l (by omega)

theorem Direct.transfer (dir : Direct b u d h T f g) (hf : Up f) (hg : Up g) (hF : Up F) (hG : Up G)
    (e : tab h 0 f = tab h 0 F) (z : tab h 0 g = tab h 0 G) :
    Direct b u d h T F G := by
  intro a c lo hi l r p v
  obtain ⟨w,s,run⟩ := dir a c lo hi l r p v
  refine ⟨w,compareSame s (alikeSlice hf hF e lo hi) (alikeSlice hg hG z lo hi),?_⟩
  unfold tableArgs at *
  rwa [←e,←z]

def Represents (xs : List (StripWord h M)) (f : Curve) := ∃ x ∈ xs, x.name = tab h 0 f

theorem Represents.childOf (hp : 2 ≤ b.cap) (r : Represents xs f)
    (l : aligned (step h u) i) (hi : i+step h u ≤ width h) :
    Represents (offspring u xs) (shifted f i) := by
  obtain ⟨k,lt,rfl⟩ := toIndex l hi
  obtain ⟨x,m,e⟩ := r
  refine ⟨child u x k,List.mem_flatMap.mpr ⟨_,m,itemsMem.mpr ⟨k,lt,rfl⟩⟩,?_⟩
  rw [StripWord.name,childEq _ lt]
  have z := pullRun hp l hi x.curve arg
  unfold StripWord.name at e
  rw [e] at z
  exact z.unique (pullRun hp l hi f arg)

def Books (b : Budget) (u d : Nat) (xs : List (StripWord h M)) (T : V) :=
  ∀ f g, Up f → Up g → Represents xs f → Represents xs g → Across b u d h T f g

theorem nameKey (x y : StripWord h M) :
    x.name = y.name ↔ (orderKeys h M 0 (width h)).key x = (orderKeys h M 0 (width h)).key y :=
  same_tab x.mono y.mono

theorem Represents.retain (r : Represents xs f) (s : Sorted (orderKeys h M 0 (width h)) xs ys) :
    Represents ys f := by
  obtain ⟨x,hx,e⟩ := r
  obtain ⟨y,hy,w⟩ := s.covers _ hx
  exact ⟨_,hy,((nameKey x y).mpr w).symm.trans e⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Generate rank tables from the roots downwards. Before expanding
a layer, coalesce the complete normalized words in it. -/

def bookArgs (u h m d : Nat) (xs : V) :=
  V.pair (.pair (.num u) (.num (width u))) (.pair (.num (width h)) (page h m d xs))

def getGrid : Code :=
  let w := arg.R.L
  let t := (w.quot arg.L.R).larger (lit 1)
  (w.fork t).fork arg.R.R

def getShort : Code :=
  let s := arg.L.L
  let page := arg.L.R
  let cmp := (lit 0).fork (page.L.fork (s.L.fork s.L))
  (cmp.fork page.R.R).seq (sortCode orderCmp)

def getNext : Code :=
  let u := arg.R.R.L
  let d := arg.R.L.L.R
  let page := arg.R.L.R
  let data := (page.L.minus u.L).fork (page.R.L.fork ((arg.R.L.L.fork arg.L).seq grow))
  u.fork (d.fork data)

def getBooks : Code := getShort.keep (getNext.seq .again)

def booksBody : Code :=
  let visit := Code.test ((lit 1).less arg.L.L.R) getBooks (lit 0)
  let save := (arg.L.fork visit).seq (arg.L.L.fork (arg.L.R.fork arg.R))
  getGrid.keep ((arg.L.seq initGrid).fork save |>.seq arg.R)

def books := Code.fn booksBody

def levelSteps (H u S d t : Nat) :=
  gridSteps H u S d t + sortSteps (orderTime H) S t + growSteps S H u + 1

def bookSteps (H u S d t h : Nat) := (h+1)*levelSteps H u S d t

structure Roster (b : Budget) (H u M m S d t : Nat) (U : List V) : Prop where
  hp : 2 ≤ b.cap
  cap : width H+1 ≤ b.cap
  letters : M ≤ b.cap
  size : S ≤ width t
  fits : S ≤ m^d
  pos : 0 < m
  mc : m ≤ b.cap
  dc : d ≤ b.cap
  span : 0 < u
  room : (U.length+2)*width u ≤ S

variable {H h u M m d S t n j a i k : Nat} {b c : Budget} {U : List V} {T w : V} {p : Code}
  {xs ys : List (StripWord h M)}

theorem stepDiv (h u : Nat) : max (width h / width u) 1 = step h u := by
  rcases Nat.le_total u h with le|le
  · have w := step_full h u
    rw [Nat.min_eq_right le,Nat.mul_comm] at w
    have eq : width h / width u = step h u := by
      rw [← w,Nat.mul_div_cancel _ (width_pos _)]
    rw [eq,Nat.max_eq_left (step_pos ..)]
  · have hi : width h / width u ≤ 1 := by
      apply Nat.le_of_mul_le_mul_right _ (width_pos u)
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.div_mul_le_self ..) (width_mono le)
    rw [Nat.max_eq_right hi,step,show h-u=0 by omega,width_zero]

theorem gridWire (one : 1 ≤ b.cap) (u h m d : Nat) (w : V) (p : Code) :
    Wire b p getGrid (bookArgs u h m d w) (gridArg h u m d w) := by
  have v := Work.same b p (bookArgs u h m d w)
  have a := ((v.R.L.quot v.L.R).larger (Work.lit one)).out (congrArg V.num (stepDiv h u))
  exact (v.R.L.fork a).fork v.R.R

def bookX (u h m d : Nat) (w : V) :=
  V.pair (gridArg h u m d w) (bookArgs u h m d w)

theorem levelRun (ok : CanBuild b h u M m d t xs) (p : Code) :
    ∃ ys, Sorted (orderKeys h M 0 (width h)) xs ys ∧
      Work b p getShort (bookX u h m d (line StripWord.name xs))
        (line StripWord.name ys) (sortSteps (orderTime h) xs.length t) := by
  have ord := canOrder (Nat.zero_le _) (Nat.le_refl (width h)) ok.hp ok.letters
  obtain ⟨ys,s,r⟩ := sortRun ord ok.size p
  have e := Work.same b p (bookX u h m d (line StripWord.name xs))
  have q := Work.zero.fork (e.L.R.L.fork (e.L.L.L.fork e.L.L.L))
  exact ⟨_,s,(q.fork e.L.R.R.R).use r⟩

theorem nextRun (hp : 2 ≤ b.cap) (cap : width h ≤ b.cap) (ys : List (StripWord h M))
    (w : V) (u m d : Nat) (p : Code) :
    Work b p getNext (.pair (line StripWord.name ys) (bookX u h m d w))
      (bookArgs u (h-u) m d (line StripWord.name (offspring u ys))) (growSteps ys.length h u) := by
  have e := Work.same b p (V.pair (line StripWord.name ys) (bookX u h m d w))
  have v := e.R.L.R
  have g := (e.R.L.L.fork e.L).use (growRun hp cap ys u p)
  have data := (v.L.minus e.R.R.L.L).fork (v.R.L.fork g)
  exact (e.R.R.L.fork (e.R.L.L.R.fork data)).weaken (by omega)

theorem nextCached (h' : Cached b p getNext (.pair (line StripWord.name ys) (bookX u h m d w))) :
    Cached b p grow (.pair (scale h u) (line StripWord.name ys)) := by
  have e := Work.same b p (V.pair (line StripWord.name ys) (bookX u h m d w))
  exact h'.fork.2.fork.2.fork.2.fork.2.after (e.R.L.L.fork e.L)

theorem Roster.ready (r : Roster b H u M m S d t U) (le : h ≤ H) (sz : xs.length ≤ S)
    (ne : xs ≠ []) : CanBuild b h u M m d t xs :=
  ⟨r.hp,Nat.le_trans (Nat.succ_le_succ (width_mono le)) r.cap,r.letters,
    Nat.le_trans sz r.size,Nat.le_trans sz r.fits,ne,r.pos,r.mc,r.dc⟩

theorem Roster.nextSize (r : Roster b H u M m S d t U)
    (kept : ∀ x ∈ xs, Kept U h x.name) (s : Sorted (orderKeys h M 0 (width h)) xs ys) :
    (offspring u ys).length ≤ S := by
  have n := s.sorted.count (stock U h) StripWord.name (fun x y => (nameKey x y).mp)
    (fun _ hy => (kept _ (s.subset hy)).mem)
  simp only [stock,List.length_cons] at n
  exact Nat.le_trans (offspringSize ..) (Nat.le_trans
    (Nat.mul_le_mul n (width_mono (Nat.min_le_right h u))) r.room)

theorem Roster.nextNe (_r : Roster b H u M m S d t U) (ne : xs ≠ [])
    (s : Sorted (orderKeys h M 0 (width h)) xs ys) : offspring u ys ≠ [] := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil xs ne
  obtain ⟨y,hy,_⟩ := s.covers _ m
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr
    ⟨y,hy,itemsMem.mpr ⟨0,show 0 < arity h u from width_pos _,rfl⟩⟩ :
      child u y 0 ∈ offspring u ys)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {h H u n m S t d M : Nat} {b c : Budget} {U : List V} {p : Code}
  {xs ys : List (StripWord h M)}

theorem sortMono (le : h ≤ H) (sz : n ≤ S) :
    sortSteps (orderTime h) n t ≤ sortSteps (orderTime H) S t := by
  unfold sortSteps orderTime
  repeat' first | exact Nat.le_refl _ | exact le | exact sz | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem gridMono (le : h ≤ H) (sz : n ≤ S) :
    gridSteps h u n d t ≤ gridSteps H u S d t := by
  have w := width_mono (show min h u ≤ min H u by omega)
  unfold gridSteps squareSteps gridWidth rankSteps sortSteps seekSteps orderSteps orderTime
  repeat' first | exact Nat.le_refl _ | exact le | exact w | exact sz | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem growMono (le : h ≤ H) (sz : n ≤ S) : growSteps n h u ≤ growSteps S H u := by
  have w := width_mono (show min h u ≤ min H u by omega)
  unfold growSteps gatherCost enumCost arity
  repeat' first | exact Nat.le_refl _ | exact w | exact sz | apply Nat.add_le_add | apply Nat.mul_le_mul

def extra (n h u S H d t : Nat) :=
  sortSteps (orderTime h) n t + (growSteps n h u + h*levelSteps H u S d t)

theorem visitBound (le : h ≤ H) (sz : n ≤ S) :
    0 + (gridSteps h u n d t + (0 + extra n h u S H d t + 0) + 0) + 1 ≤
      bookSteps H u S d t h := by
  have a := gridMono (u := u) (d := d) (t := t) le sz
  have c := sortMono (t := t) le sz
  have e := growMono (u := u) le sz
  rw [bookSteps,Nat.succ_mul,extra]
  unfold levelSteps at *
  omega

def visit : Code := .test ((lit 1).less arg.L.L.R) getBooks (lit 0)

def TailReady (b : Budget) (u d : Nat) (xs : List (StripWord h M)) (T : V) :=
  u < h → (∀ f, Represents xs f → QuickChild b h u f) ∧
    ∀ f g, Up f → Up g → Represents xs f → Represents xs g →
      ∀ i, aligned (step h u) i → i+step h u ≤ width h →
        Across b u d (h-u) T (shifted f i) (shifted g i)

def Constructed (b : Budget) (t : Nat) (q : Code) (x : V)
    (P : Budget → V → Prop) :=
  ∀ p, ∃ T, Work b p q x T t ∧ ∀ c : Budget, c.cap = b.cap → Cached c p q x → P c T

def Made (b : Budget) (H u m S d t : Nat) (xs : List (StripWord h M)) :=
  Constructed b (bookSteps H u S d t h) books (bookArgs u h m d (line StripWord.name xs))
    (fun c T => Books c u d xs T)

def MadeTail (b : Budget) (H u m S d t : Nat) (xs : List (StripWord h M)) :=
  let x := bookX u h m d (line StripWord.name xs)
  ∃ T, Work b booksBody visit x T (extra xs.length h u S H d t) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c booksBody visit x → TailReady c u d xs T

theorem finishBooks (ok : CanBuild b h u M m d t xs) (le : h ≤ H) (sz : xs.length ≤ S)
    (tail : MadeTail b H u m S d t xs) : Made b H u m S d t xs := by
  intro p
  obtain ⟨T,v,good⟩ := tail
  let w := line StripWord.name xs
  have hp := ok.hp
  have first := gridWire (by omega : 1 ≤ b.cap) u h m d w booksBody
  have e := Work.same b booksBody (bookX u h m d w)
  have grid := e.L.use (gridRun ok booksBody)
  have z := Work.same b booksBody (.pair (gridArg h u m d w) T)
  have copy := (e.L.fork v).seq (z.L.L.fork (z.L.R.fork z.R))
  have g := Work.same b booksBody (V.pair (.num 0) (layer h u (page h m d w) T))
  have run := first.keep ((grid.fork copy).seq g.R)
  refine ⟨_,(Work.enter run).weaken (visitBound le sz),?_⟩
  intro c eq hot
  have one : 1 ≤ c.cap := by omega
  have u' := (hot.body.after ((gridWire one u h m d w booksBody).fork (Work.same ..))).before.fork
  have tailHot := good c eq u'.2.before.fork.2
  have e' := Work.same c booksBody (bookX u h m d w)
  have gridHot := u'.1.after e'.L
  intro f g' hf hg rf rg
  have dir : Direct c u d h (page h m d w) f g' := by
    obtain ⟨x,hx,ex⟩ := rf
    obtain ⟨y,hy,ey⟩ := rg
    exact (directGrid ok eq gridHot hx hy).transfer x.mono y.mono hf hg ex ey
  by_cases stop : h ≤ u
  · exact .last stop dir
  obtain ⟨child,lower⟩ := tailHot (by omega)
  exact .more (by omega) dir (child _ rf) (child _ rg) (lower _ _ hf hg rf rg)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {h H u n m S t d M : Nat} {b c : Budget} {U : List V} {p : Code}
  {xs ys : List (StripWord h M)}

theorem visitCost (sm : n ≤ m) (lt : u < h) (pos : 0 < u) :
    sortSteps (orderTime h) m t + (growSteps n h u + bookSteps H u S d t (h-u)) ≤
      extra m h u S H d t := by
  unfold extra bookSteps
  exact Nat.add_le_add_left (Nat.add_le_add (growMono (Nat.le_refl _) sm)
    (Nat.mul_le_mul_right _ (by omega))) _

theorem visitOne (pos : 0 < u) (lt : u < h) (ok : CanBuild b h u M m d t xs)
    (s : Sorted (orderKeys h M 0 (width h)) xs ys)
    (short : Work b booksBody getShort (bookX u h m d (line StripWord.name xs))
      (line StripWord.name ys) (sortSteps (orderTime h) xs.length t))
    (lower : Made b H u m S d t (offspring u ys)) :
    ∃ T, Work b booksBody visit (bookX u h m d (line StripWord.name xs)) T (extra xs.length h u S H d t) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c booksBody visit (bookX u h m d (line StripWord.name xs)) →
        TailReady c u d xs T := by
  let w := line StripWord.name xs
  have hp := ok.hp
  have hi := ok.cap
  have nx := nextRun hp (Nat.le_of_succ_le hi) ys w u m d booksBody
  obtain ⟨T,run,good⟩ := lower arg
  have z := short.keep (nx.seq run.again)
  have e := Work.same b booksBody (bookX u h m d w)
  have small : 1 < step h u := width_mono (by omega : 1 ≤ h-u)
  have go : Work b booksBody visit (bookX u h m d w) T (extra xs.length h u S H d t) := (Work.lit (by omega : 1 ≤ b.cap)).lt e.L.L.R small
    (z.weaken (visitCost s.size lt pos))
  refine ⟨T,go,?_⟩
  intro c eq hot _
  have e' := Work.same c booksBody (bookX u h m d w)
  have a := hot.lt (Work.lit (by omega : 1 ≤ c.cap)) e'.L.L.R small
  have v := recover a (short.fork (Work.same ..)) eq
  have slots := nextCached v.before
  have ready := good c eq (recover v nx eq).unroll
  have two : 2 ≤ c.cap := by omega
  constructor
  · intro f r
    obtain ⟨x,hx,w⟩ := r.retain s
    exact knownChild two (by omega) slots hx w
  · intro f g hf hg rf rg i align top
    exact ready _ _ (shifted_up hf i) (shifted_up hg i)
      ((rf.retain s).childOf two align top) ((rg.retain s).childOf two align top)

theorem buildBooks {h : Nat} {xs : List (StripWord h M)} (r : Roster b H u M m S d t U)
    (le : h ≤ H) (sz : xs.length ≤ S) (ne : xs ≠ [])
    (held : ∀ x ∈ xs, Kept U h x.name) : Made b H u m S d t xs := by
  have ok := r.ready le sz ne
  apply finishBooks ok le sz
  rcases Nat.lt_or_ge u h with lt|stop
  · obtain ⟨ys,s,short⟩ := levelRun ok booksBody
    have lower := buildBooks r (h := h-u) (by omega) (r.nextSize held s) (r.nextNe ne s)
      (preserves (fun x hx => held _ (s.subset hx)) _)
    exact visitOne r.span lt ok s short lower
  · have hp := ok.hp
    have e := Work.same b booksBody (bookX u h m d (line StripWord.name xs))
    have w : step h u ≤ 1 := by rw [step,show h-u=0 by omega,width_zero]; exact Nat.le_refl _
    exact ⟨_,((Work.lit (by omega : 1 ≤ b.cap)).ge e.L.L.R w Work.zero).weaken
      (Nat.zero_le _),fun _ _ _ bad => False.elim (Nat.not_lt.mpr stop bad)⟩
termination_by h
decreasing_by have := r.span; omega

end RangeLIS.Fast
