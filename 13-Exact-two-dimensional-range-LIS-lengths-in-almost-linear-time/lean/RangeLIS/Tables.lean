module

public import RangeLIS.Scores

@[expose] public section

/-!
Normalized aligned jump trees. Crossing a cut, comparing scores, and splicing an envelope.
-/

/-! The label of a leaf is the increment at its position. -/

namespace RangeLIS

def jump (f : Curve) (p : Nat) := f (p+1) - f p

end RangeLIS

/-!
Logical interpretation of the aligned tree for a curve. A leaf stores
one jump. Each node stores the total increment in its interval. The code
will build these trees by sharing. The canonical description below is
also useful for recognizing equal arguments of calls.
-/

namespace RangeLIS

def width (h : Nat) := 2^h

@[simp] theorem width_zero : width 0 = 1 := rfl
theorem width_next (h : Nat) : width (h+1) = width h + width h := by
  simp [width,Nat.pow_succ,Nat.mul_two]

theorem width_pos (h : Nat) : 0 < width h := Nat.pow_pos (by decide)

theorem width_mono {h d : Nat} (hd : h ≤ d) : width h ≤ width d :=
  Nat.pow_le_pow_right (by decide) hd

def mass (h s : Nat) (f : Curve) := f (s+width h) - f s

def tab : Nat → Nat → Curve → V
  | 0, s, f => .pair (.num (mass 0 s f)) (.num 0)
  | h+1, s, f => .pair (.num (mass (h+1) s f))
      (.pair (tab h s f) (tab h (s+width h) f))

variable {h d s t a : Nat} {f g : Curve}

@[simp] theorem tab_mass (h s f) : (tab h s f).left = .num (mass h s f) := by
  cases h <;> rfl

@[simp] theorem tab_L (h s f) : (tab (h+1) s f).right.left = tab h s f := rfl

theorem mass_zero (s f) : mass 0 s f = jump f s := rfl

theorem mass_add (h s : Nat) (hf : Up f) :
    f s + mass h s f = f (s+width h) :=
  Nat.add_sub_of_le (hf _ _ (Nat.le_add_right _ _))

theorem mass_next (h s : Nat) (hf : Up f) :
    mass (h+1) s f = mass h s f + mass h (s+width h) f := by
  have := mass_add (h+1) s hf
  rw [width_next,← Nat.add_assoc] at this
  have := mass_add h s hf
  have := mass_add h (s+width h) hf
  omega

theorem mass_le (hf : Up f) (c : f (s+width h) ≤ a) : mass h s f ≤ a := by
  have := mass_add h s hf
  omega

theorem tab_jumps (hf : Up f) (hg : Up g)
    (eq : ∀ i, i < width h → jump f (s+i) = jump g (s+i)) :
    tab h s f = tab h s g := by
  induction h generalizing s with
  | zero =>
    have he : jump f s = jump g s := eq 0 (by simp)
    rw [tab,tab,mass_zero,mass_zero,he]
  | succ h ih =>
    have l := ih (s := s) (fun i hi => eq i (by rw [width_next]; omega))
    have r := ih (s := s+width h) (fun i hi => by
      rw [Nat.add_assoc]
      exact eq _ (by rw [width_next]; omega))
    have lm := congrArg V.left l
    have rm := congrArg V.left r
    simp only [tab_mass,V.num.injEq] at lm rm
    rw [tab,tab,l,r,mass_next h s hf,mass_next h s hg,lm,rm]

theorem tab_congr (eq : ∀ i, s ≤ i → i ≤ s+width h → f i = g i) :
    tab h s f = tab h s g := by
  induction h generalizing s with
  | zero =>
    rw [tab,tab,mass,mass,eq s (by omega) (by omega),eq (s+width 0) (by omega) (by omega)]
  | succ h ih =>
    have hw := width_next h
    have l := ih (s := s) fun i p q => eq i p (by omega)
    have r := ih (s := s+width h) fun i p q => eq i (by omega) (by omega)
    rw [tab,tab,l,r,mass,mass,eq s (by omega) (by omega),
      eq (s+width (h+1)) (by omega) (by omega)]

/-- Only positive subtrees need to be tracked. Labels remember absolute
positions for the count. They are absent from the program. -/
structure Label where
  height : Nat
  pos : Nat
  value : V

abbrev Pool := List Label

def lab (h s : Nat) (f : Curve) : Label := ⟨h,s,tab h s f⟩

def Mark (U : Pool) (h s : Nat) (f : Curve) :=
  mass h s f ≠ 0 → lab h s f ∈ U

inductive Held (U : Pool) : Nat → Nat → Curve → Prop
  | leaf {s : Nat} {f : Curve} : Mark U 0 s f → Held U 0 s f
  | link {h s : Nat} {f : Curve} : Mark U (h+1) s f → Held U h s f → Held U h (s+width h) f → Held U (h+1) s f

variable {U W : Pool}

theorem Held.root (hc : Held U h s f) : Mark U h s f := by
  cases hc with
  | leaf m | link m => exact m

theorem Held.left (hc : Held U (h+1) s f) : Held U h s f := by cases hc; assumption

theorem Held.right (hc : Held U (h+1) s f) : Held U h (s+width h) f := by cases hc; assumption

theorem Held.mono (hc : Held U h s f) (inc : U ⊆ W) : Held W h s f := by
  induction hc with
  | leaf m => exact .leaf (fun k => inc (m k))
  | link m _ _ a b => exact .link (fun k => inc (m k)) a b

theorem Held.extend (hc : Held U h s f) (L : Pool) : Held (L++U) h s f :=
  hc.mono (List.subset_append_right _ _)

theorem Held.constant (h s : Nat) (U : Pool) : Held U h s (fun _ => 0) := by
  induction h generalizing s with
  | zero => exact .leaf (fun k => False.elim (k rfl))
  | succ h ih => exact .link (fun k => False.elim (k rfl)) (ih _) (ih _)

theorem Mark.change (hc : Mark U h s f) (eq : tab h s f = tab h s g) :
    Mark U h s g := by
  have m := congrArg V.left eq
  simp only [tab_mass,V.num.injEq] at m
  simpa only [Mark,lab,m,eq] using hc

theorem Held.change (hc : Held U h s f) (eq : tab h s f = tab h s g) :
    Held U h s g := by
  induction hc with
  | leaf m => exact .leaf (m.change eq)
  | link m _ _ a b =>
    exact .link (m.change eq) (a (congrArg (fun e => e.right.left) eq))
      (b (congrArg (fun e => e.right.right) eq))

theorem Held.congr (hc : Held U h s f) (eq : ∀ i, s ≤ i → i ≤ s+width h → f i = g i) :
    Held U h s g :=
  hc.change (tab_congr eq)

theorem Held.linked (hl : Held U h s f) (hr : Held U h (s+width h) f) :
    Held (lab (h+1) s f :: U) (h+1) s f := by
  exact .link (fun _ => .head _) (hl.mono (List.subset_cons_of_subset _ (List.Subset.refl _)))
    (hr.mono (List.subset_cons_of_subset _ (List.Subset.refl _)))

end RangeLIS

/-!
A split within a segment takes a prefix of the first curve and the
complementary prefix of the reflected second curve. Peak measures this
sum relative to the two values just before the segment.
-/

namespace RangeLIS

def Best (a b : Nat) (f : Curve) (k : Nat) :=
  (∃ i, a ≤ i ∧ i ≤ b ∧ f i = k) ∧ ∀ i, a ≤ i → i ≤ b → f i ≤ k

def Peak (f g : Curve) (h s t a b k : Nat) :=
  Best a b (fun i => f (s+i) + g (t+width h-i)) (k + f s + g t)

end RangeLIS

namespace RangeLIS
open Code

/-- Combine adjacent subtrees, computing their new mass. -/
def linkCode : Code := .fork (arg.L.L.plus arg.R.L) arg

/-- Construct the common zero tree in one descent. -/
def zerosBody : Code :=
  .test arg
    (((arg.minus (.lit 1)).seq .again).seq ((arg.fork arg).seq linkCode))
    (.fork (.lit 0) (.lit 0))

def zerosCode : Code := .fn zerosBody

/-- Arguments are the current tree, the one-based position and the width. -/
def setBody : Code :=
  let v := arg.L
  let k := arg.R.L
  let m := arg.R.R.quot (.lit 2)
  .test v.R.tag
    ((.test (m.less k)
        (.fork v.R.L ((v.R.R.fork ((k.minus m).fork m)).seq .again))
        (.fork ((v.R.L.fork (k.fork m)).seq .again) v.R.R) : Code).seq linkCode)
    (.fork (.lit 1) (.lit 0))

def setCode : Code := .fn setBody

def setArgs (v : V) (k m : Nat) := V.pair v (.pair (.num k) (.num m))

variable {b : Budget} {p r : Code} {U : Pool} {f g : Curve} {h s x : Nat}

theorem link_work (hf : Up f) (ok : mass (h+1) s f ≤ b.cap) :
    Wire b p linkCode (.pair (tab h s f) (tab h (s+width h) f)) (tab (h+1) s f) := by
  have e := Work.same b p (.pair (tab h s f) (tab h (s+width h) f))
  rw [mass_next h s hf] at ok
  have a := e.left.L.out (tab_mass _ _ _)
  have c := e.right.L.out (tab_mass _ _ _)
  have w := (a.plus c ok).fork e
  rw [← mass_next h s hf] at w
  exact w

theorem zeros_work (b : Budget) (p : Code) (hp : 1 ≤ b.cap) (h s : Nat) :
    Work b p zerosCode (.num h) (tab h s (fun _ => 0)) (h+1) := by
  have c : Up (fun _ => 0) := fun _ _ _ => Nat.le_refl _
  induction h generalizing s with
  | zero =>
    apply Work.enter
    exact (Work.same b zerosBody (.num 0)).iszero (Work.zero.fork Work.zero)
  | succ h ih =>
    have a := Work.same b zerosBody (.num (h+1))
    have k := (a.minus (Work.lit hp)).use (ih s).again
    have t := Work.same b zerosBody (tab h s (fun _ => 0))
    have eq : tab h s (fun _ => 0) = tab h (s+width h) (fun _ => 0) := by
      suffices ∀ i j, tab h i (fun _ => 0) = tab h j (fun _ => 0) from this _ _
      clear ih k t a
      induction h with
      | zero => exact fun _ _ => rfl
      | succ h ih =>
        intro i j
        rw [tab, tab, ih i j, ih (i+width h) (j+width h)]
        rfl
    have e : mass (h+1) s (fun _ => 0) ≤ b.cap := Nat.zero_le _
    have g := (t.fork (t.out eq)).seq (link_work c e)
    apply Work.enter
    exact a.nz (by omega) (k.seq g)

theorem start_jump (w : List Nat) (x p : Nat) :
    jump (start x w) p = if p+1 = x then 1 else jump (score w x) p := by
  unfold jump start
  by_cases xp : x ≤ p
  · rw [ite_eq_left xp,ite_eq_left (show x ≤ p+1 by omega),ite_eq_right (by omega)]
    omega
  · have z := cap_zero w (show p ≤ x by omega)
    have zz := cap_zero w (show p+1 ≤ x by omega)
    split <;> split <;> omega

theorem width_half (h : Nat) : width (h+1) / 2 = width h := by
  rw [width_next]
  omega

def Extended (U : Pool) (h s : Nat) (f : Curve) (k : Nat) : Prop :=
  ∃ L : Pool, L.length ≤ k ∧ Held (L++U) h s f

theorem Held.extendZero (hc : Held U h s f) (n : Nat) : Extended U h s f n :=
  ⟨[],Nat.zero_le _,hc⟩

theorem Work.use_of_seq_right_zero {t : Nat} {x y z : V}
    (e : Work b r p x y t) {q : Code} (d : Wire b r q y z) :
    Work b r (.seq p q) x z t := e.seq d

theorem set_work (hf : Up f) (hg : Up g)
    (change : ∀ i, jump g i = if i+1 = x then 1 else jump f i)
    (fit : ∀ i, g i ≤ b.cap) (hp : 2 ≤ b.cap)
    (lo : s < x) (hi : x ≤ s+width h) (old : Held U h s f) (p : Code) :
    Work b p setCode (setArgs (tab h s f) (x-s) (width h)) (tab h s g) (h+1) ∧
    Extended U h s g (h+1) := by
  induction h generalizing s with
  | zero =>
    rw [width_zero] at hi
    have e : tab 0 s g = .pair (.num 1) (.num 0) := by
      rw [tab,mass_zero,change,ite_eq_left (by omega)]
    refine ⟨?_,⟨[lab 0 s g],Nat.le_refl _,Held.leaf (fun _ => .head _)⟩⟩
    rw [e]
    apply Work.enter
    have a := Work.same b setBody (setArgs (tab 0 s f) (x-s) (width 0))
    exact a.L.R.atom ((Work.lit (by omega : 1 ≤ b.cap)).fork Work.zero)
  | succ h ih =>
    have w := width_next h
    have a := Work.same b setBody (setArgs (tab (h+1) s f) (x-s) (width (h+1)))
    have k : Wire b setBody arg.R.L (setArgs (tab (h+1) s f) (x-s) (width (h+1)))
        (.num (x-s)) := a.R.L
    have d := a.R.R.quot (Work.lit hp)
    have m := d.out (congrArg V.num (width_half h))
    have link := link_work (p := setBody) (s := s) (h := h) hg (mass_le hg (fit _))
    by_cases right : s+width h < x
    · obtain ⟨work,delta,small,live⟩ := ih right (by omega) old.right
      have eq : tab h s f = tab h s g := by
        apply tab_jumps hf hg
        intro i hi
        rw [change,ite_eq_right (by omega)]
      have argk := (k.minus m).out (congrArg V.num (show x-s-width h = x-(s+width h) by omega))
      have v := (a.L.R.R.fork (argk.fork m)).use work.again
      have t := (a.L.R.L.out eq).fork v
      have all := (old.left.change eq).extend delta
      refine ⟨?_,lab (h+1) s g :: delta,Nat.succ_le_succ small,all.linked live⟩
      apply Work.enter
      apply a.L.R.node
      apply Work.use_of_seq_right_zero _ link
      exact m.lt k (by omega) (by simpa using t)
    · obtain ⟨work,delta,small,live⟩ := ih lo (by omega) old.left
      have eq : tab h (s+width h) f = tab h (s+width h) g := by
        apply tab_jumps hf hg
        intro i hi
        rw [change,ite_eq_right (by omega)]
      have v := (a.L.R.L.fork (k.fork m)).use work.again
      have t := v.fork (a.L.R.R.out eq)
      have all := (old.right.change eq).extend delta
      refine ⟨?_,lab (h+1) s g :: delta,Nat.succ_le_succ small,live.linked all⟩
      apply Work.enter
      apply a.L.R.node
      apply Work.use_of_seq_right_zero _ link
      exact m.ge k (by omega) t

end RangeLIS

/-! Source rules for sums, maxima, and the fields of a profile. -/
namespace RangeLIS
open Code

variable {p q r : Code} {x y : V} {b : Budget} {f g : Curve}
  {i j h s t N Z u v : Nat} {U : Pool} {w : List Nat}

theorem Work.sum (a : Work b p q x (.num i) u) (c : Work b p r x (.num j) v)
    (ok : i+j ≤ b.cap) : Work b p (q.plus r) x (.num (i+j)) (u+v) := by
  apply ((a.fork c).seq (op .add)).out
  change V.num (min (i+j) b.cap) = _
  rw [Nat.min_eq_left ok]

theorem Work.best (a : Work b p q x (.num i) u) (c : Work b p r x (.num j) v) :
    Work b p (q.larger r) x (.num (max i j)) (u+v) := (a.fork c).seq (op .max)

theorem Work.tabMass (e : Wire b p q x (tab h s f)) :
    Wire b p q.L x (.num (mass h s f)) := e.L.out (tab_mass ..)

theorem Work.tabFirst (e : Wire b p q x (tab (h+1) s f)) :
    Wire b p q.R.L x (tab h s f) := e.R.L

theorem Work.tabSecond (e : Wire b p q x (tab (h+1) s f)) :
    Wire b p q.R.R x (tab h (s+width h) f) := e.R.R

end RangeLIS

/-! Split the index range at X and distribute a chain around a cap. -/

namespace RangeLIS

def Side (A : List Nat) (l r a b X c k : Nat) :=
  Best a c (fun t => box A l X a t + box A X r t b) k

variable {A C : List Nat} {l r a b X Y c i j : Nat} {T : List Point}

theorem Side.le (h : Side A l r a b X c i) (lx : l ≤ X) (xr : X ≤ r) (cb : c ≤ b) :
    i ≤ box A l r a b := by
  obtain ⟨t,lo,hi,e⟩ := h.1
  have k := score_join (part A l X) (part A X r) lo (Nat.le_trans hi cb)
  rw [part_split A lx xr] at k
  exact e ▸ k

def top (a : Nat) : List Point → Nat
  | [] => a
  | p::w => max p.y (top a w)

theorem top_bounds (T : List Point) (a c : Nat) :
    top a T ≤ c ↔ a ≤ c ∧ ∀ p ∈ T, p.y ≤ c := by
  induction T with
  | nil => simp [top]
  | cons p w ih =>
    rw [top,Nat.max_le,ih]
    simp only [List.mem_cons,forall_eq_or_imp]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem Side.covers (h : Side A l r a b X c i) (lx : l ≤ X) (xr : X ≤ r)
    (ac : a ≤ c) (path : Path A l r a b T)
    (below : ∀ p ∈ T, p.x ≤ X → p.y ≤ c) : T.length ≤ i := by
  have hT := path.in_part
  rw [← part_split (points A) lx xr] at hT
  obtain ⟨L,R,rfl,hL,hR⟩ := List.sublist_append_iff.mp hT
  let t := top a L
  obtain ⟨at',cap⟩ := (top_bounds L a t).mp (Nat.le_refl _)
  have tc : t ≤ c := by
    apply (top_bounds L a c).mpr
    exact ⟨ac,fun p hp => below _ (List.mem_append.mpr (.inl hp))
      ((part_points ..).mp (hL.subset hp)).2.2⟩
  obtain ⟨hl,hr,cross⟩ := List.pairwise_append.mp path.1
  have left : Path A l X a t L := Path.of_sublist hL (hl.imp fun h => h.2)
    fun p hp => ⟨(path.2 _ (List.mem_append.mpr (.inl hp))).2.2.2.1, cap p hp⟩
  have right : Path A X r t b R := by
    apply Path.of_sublist hR (hr.imp fun h => h.2)
    intro q hq
    obtain ⟨ay,by'⟩ := (path.2 _ (List.mem_append.mpr (.inr hq))).2.2.2
    have ty : t ≤ q.y-1 := by
      apply (top_bounds L a _).mpr
      exact ⟨by omega,fun p hp => by have := (cross p hp q hq).2; omega⟩
    exact ⟨by omega,by'⟩
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add left.le right.le) (h.2 t at' tc)

theorem Peak.toSide {N h : Nat} (size : width h = N)
    (bound : Bounded N A) (xr : X ≤ r) (rr : r ≤ A.length)
    (cb : c ≤ b) (bn : b ≤ N)
    (peak : Peak (score (part A l X) a)
      (score (part (reflect N A) (A.length-r) (A.length-X)) (N-b))
      h 0 0 a c i) :
    Side A l r a b X c i := by
  have flip : ∀ t, t ≤ c →
      score (part (reflect N A) (A.length-r) (A.length-X)) (N-b) (N-t) =
        box A X r t b := fun _ ht => box_reflect bound xr rr (by omega) bn
  simp only [Peak,Best,size,Nat.zero_add,cap_zero _ (Nat.zero_le _),Nat.add_zero] at peak
  obtain ⟨⟨t,at',tc,e⟩,bound'⟩ := peak
  constructor
  · rw [flip t tc] at e
    exact ⟨t,at',tc,e⟩
  · intro p ap pc
    have m := bound' p ap pc
    rw [flip p pc] at m
    exact m

end RangeLIS

/-!
Splicing the jump tables of ordered groups of starts. At each visited
node the first curve leads or ties just before the interval.
-/

namespace RangeLIS
open Code

def upper (f g : Curve) : Curve := fun i => max (f i) (g i)

def spliceArgs (h s : Nat) (f g : Curve) :=
  V.pair (.pair (.num (f s)) (tab h s f)) (.pair (.num (g s)) (tab h s g))

def spliceBody : Code :=
  let a := arg.L.L
  let u := arg.L.R
  let b := arg.R.L
  let v := arg.R.R
  let al := a.plus u.R.L.L
  let bl := b.plus v.R.L.L
  let first := ((a.fork u.R.L).fork (b.fork v.R.L)).seq .again
  let second := ((al.fork u.R.R).fork (bl.fork v.R.R)).seq .again
  .test ((a.plus u.L).less (b.plus v.L))
    (.test u.R.tag
      ((.test (al.less bl) (first.fork v.R.R) (u.R.L.fork second) : Code).seq linkCode)
      (.fork ((b.plus v.L).minus a) (.lit 0))) u

def spliceCode : Code := .fn spliceBody

variable {b : Budget} {p : Code} {U : Pool} {f g : Curve} {h s : Nat}

theorem Up.upper (hf : Up f) (hg : Up g) : Up (upper f g) :=
  fun i j ij => Nat.max_le.mpr ⟨Nat.le_trans (hf i j ij) (Nat.le_max_left _ _),
    Nat.le_trans (hg i j ij) (Nat.le_max_right _ _)⟩

def Fits (b : Budget) (f : Curve) := ∀ i, f i ≤ b.cap

theorem Fits.upper (hf : Fits b f) (hg : Fits b g) : Fits b (upper f g) :=
  fun i => Nat.max_le.mpr ⟨hf i,hg i⟩

theorem Work.endValue {x : V} {a q : Code} (wa : Wire b p a x (.num (f s)))
    (wq : Wire b p q x (tab h s f)) (hf : Up f) (ok : Fits b f) :
    Wire b p (a.plus q.L) x (.num (f (s+width h))) := by
  have z := mass_add h s hf
  exact (wa.plus (wq.L.out (tab_mass ..)) (z.symm ▸ ok (s+width h))).out (congrArg V.num z)

theorem CutWins.before (cross : CutWins f g) {t : Nat} (stop : g t ≤ f t) :
    ∀ i, i ≤ t → f i = upper f g i := by
  intro i hi
  exact (Nat.max_eq_left (Nat.le_of_not_lt fun k => Nat.not_lt.mpr stop (cross i t hi k))).symm

theorem CutWins.after (cross : CutWins f g) {t : Nat} (win : f t < g t) :
    ∀ i, t ≤ i → g i = upper f g i :=
  fun i ti => (Nat.max_eq_right (Nat.le_of_lt (cross t i ti win))).symm

theorem splice_work (hf : Up f) (hg : Up g)
    (of' : Fits b f) (og : Fits b g) (cross : CutWins f g)
    (first : g s ≤ f s) (hu : Held U h s f) (hv : Held U h s g) (p : Code) :
    Work b p spliceCode (spliceArgs h s f g) (tab h s (upper f g)) (h+1) ∧
    Extended U h s (upper f g) (h+1) := by
  induction h generalizing s with
  | zero =>
    have e := Work.same b spliceBody (spliceArgs 0 s f g)
    have a := e.left.left.endValue e.left.right hf of'
    have d := e.right.left.endValue e.right.right hg og
    by_cases win : f (s+width 0) < g (s+width 0)
    · have eq : tab 0 s (upper f g) =
          .pair (.num (g (s+width 0) - f s)) (.num 0) := by
        rw [tab,mass]
        simp only [upper,Nat.max_eq_right (Nat.le_of_lt win),Nat.max_eq_left first]
      refine ⟨?_,⟨[lab 0 s (upper f g)],Nat.le_refl _,.leaf (fun _ => .head _)⟩⟩
      rw [eq]
      apply Work.enter
      apply a.lt d win
      exact e.left.right.R.atom ((d.minus e.left.left).fork Work.zero)
    · have h := fun i (_ : s ≤ i) (k : i ≤ s+width 0) =>
        cross.before (Nat.le_of_not_lt win) i k
      refine ⟨?_,(hu.congr h).extendZero _⟩
      apply Work.enter
      exact a.ge d (Nat.le_of_not_lt win) (e.left.right.out (tab_congr h))
  | succ h ih =>
    have e := Work.same b spliceBody (spliceArgs (h+1) s f g)
    have a := e.left.left.endValue e.left.right hf of'
    have d := e.right.left.endValue e.right.right hg og
    by_cases win : f (s+width (h+1)) < g (s+width (h+1))
    · have al := e.left.left.endValue (e.left.right.R.L.out (tab_L ..)) hf of'
      have dl := e.right.left.endValue (e.right.right.R.L.out (tab_L ..)) hg og
      have link := link_work (p := spliceBody) (s := s) (h := h)
        (hf.upper hg) (mass_le (hf.upper hg) (of'.upper og _))
      by_cases mid : f (s+width h) < g (s+width h)
      · obtain ⟨w,L,l,u⟩ := ih first hu.left hv.left
        have eq := fun i (k : s+width h ≤ i) (_ : i ≤ s+width h+width h) =>
          cross.after mid i k
        have r := (hv.right.congr eq).extend L
        refine ⟨?_,lab (h+1) s (upper f g)::L,Nat.succ_le_succ l,u.linked r⟩
        apply Work.enter
        apply a.lt d win
        apply e.left.right.R.node
        apply Work.use_of_seq_right_zero _ link
        have left := ((e.left.left.fork e.left.right.R.L).fork
          (e.right.left.fork e.right.right.R.L)).use w.again
        exact al.lt dl mid (left.fork (e.right.right.R.R.out (tab_congr eq)))
      · obtain ⟨w,L,l,u⟩ := ih (Nat.le_of_not_lt mid) hu.right hv.right
        have eq := fun i (_ : s ≤ i) (k : i ≤ s+width h) =>
          cross.before (Nat.le_of_not_lt mid) i k
        have left := (hu.left.congr eq).extend L
        refine ⟨?_,lab (h+1) s (upper f g)::L,Nat.succ_le_succ l,left.linked u⟩
        apply Work.enter
        apply a.lt d win
        apply e.left.right.R.node
        apply Work.use_of_seq_right_zero _ link
        have right := ((al.fork e.left.right.R.R).fork (dl.fork e.right.right.R.R)).use w.again
        apply al.ge dl (Nat.le_of_not_lt mid)
        simpa using (e.left.right.R.L.out (tab_congr eq)).fork right
    · have eq := fun i (_ : s ≤ i) (k : i ≤ s+width (h+1)) =>
        cross.before (Nat.le_of_not_lt win) i k
      refine ⟨?_,(hu.congr eq).extendZero _⟩
      apply Work.enter
      exact (a.ge d (Nat.le_of_not_lt win) (e.left.right.out (tab_congr eq))).weaken (by omega)

end RangeLIS
