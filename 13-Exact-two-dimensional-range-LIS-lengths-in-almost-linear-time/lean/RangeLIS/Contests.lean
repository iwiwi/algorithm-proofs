module

public import RangeLIS.Guides
public import RangeLIS.Histories

@[expose] public section

/-!
From a score contest at a cut to a guide with a prescribed number of levels.
-/

/-!
A complete tree of unit jumps uses one shared subtree at each
height. Replace the zero prefix up to the floor on a single path.
-/

namespace RangeLIS
open Code

def unitBody : Code :=
  .test arg
    (((arg.minus (lit 1)).seq .again).seq ((arg.fork arg).seq linkCode))
    ((lit 1).fork (lit 0))

def extendFloorArgs (w : List Nat) (a h s : Nat) :=
  V.pair (.pair (tab h s (score w a)) (tab h s id)) (.num (a-s))

def extendFloorBody : Code :=
  let z := arg.L.L
  let t := arg.L.R
  let m := t.R.L.L
  let i := arg.R
  let low := ((z.R.L.fork t.R.L).fork i).seq .again
  let high := ((z.R.R.fork t.R.R).fork (i.minus m)).seq .again
  let join : Code := .test (m.less i) (t.R.L.fork high) (low.fork z.R.R)
  .test t.R.tag (join.seq linkCode) (.test i t z)

def extendFloorCode : Code :=
  (((arg.L.fork (arg.R.L.seq (.fn unitBody))).fork arg.R.R)).seq (.fn extendFloorBody)

variable {a h s H : Nat} {b : Budget} {w : List Nat} {p : Code}

theorem id_mass (h s : Nat) : mass h s id = width h := by simp [mass]

theorem unit_same (h s t : Nat) : tab h s id = tab h t id := by
  induction h generalizing s t with
  | zero => rw [tab,tab,id_mass,id_mass]
  | succ h ih => rw [tab,tab,id_mass,id_mass,ih s t,ih (s+width h) (t+width h)]

theorem unit_work (cap : width h ≤ b.cap) (s : Nat) (p : Code) :
    Work b p (.fn unitBody) (.num h) (tab h s id) (h+1) := by
  have one : 1 ≤ b.cap := Nat.le_trans (width_pos _) cap
  induction h generalizing s with
  | zero =>
    have t := Work.same b unitBody (.num 0)
    rw [tab,id_mass,width_zero]
    exact Work.enter (t.iszero ((Work.lit one).fork Work.zero))
  | succ h ih =>
    have a := Work.same b unitBody (.num (h+1))
    have q := (a.minus (Work.lit one)).use
      (ih (Nat.le_trans (width_mono (Nat.le_succ _)) cap) s).again
    have t := Work.same b unitBody (tab h s id)
    have g := (t.fork (t.out (unit_same ..))).seq (link_work (fun _ _ h => h : Up id)
      (by rw [id_mass]; exact cap : mass (h+1) s id ≤ b.cap))
    exact Work.enter (a.nz (Nat.succ_ne_zero h) (q.seq g))

theorem extendFloor_before (w : List Nat) (le : s+width h ≤ a) :
    tab h s id = tab h s (padded w a) :=
  tab_congr fun _ _ hi => (padded_low w (Nat.le_trans hi le)).symm

theorem extendFloor_after (w : List Nat) (le : a ≤ s) :
    tab h s (score w a) = tab h s (padded w a) := by
  apply tab_jumps (score_up w a) (padded_up w a)
  intro i hi
  rw [jump,jump,padded_high w (by omega : a ≤ s+i+1),padded_high w (by omega : a ≤ s+i)]
  omega

theorem extendFloor_work (w : List Nat) (lo : s ≤ a) (hi : a ≤ s+width h) (cap : s+width h ≤ b.cap)
    (p : Code) :
    Work b p (.fn extendFloorBody) (extendFloorArgs w a h s) (tab h s (padded w a)) (h+1) := by
  induction h generalizing s with
  | zero =>
    have t := Work.same b extendFloorBody (extendFloorArgs w a 0 s)
    have wh := width_zero
    apply Work.enter
    apply t.L.R.R.atom
    by_cases lt : s < a
    · exact t.R.nz (by omega) (t.L.R.out (extendFloor_before w (by omega)))
    · have e := t.R.out (congrArg V.num (show a-s = 0 by omega))
      exact e.iszero (t.L.L.out (extendFloor_after w (by omega)))
  | succ h ih =>
    have t := Work.same b extendFloorBody (extendFloorArgs w a (h+1) s)
    have m := (t.L.R.R.L.L.out (tab_mass h s id)).out (congrArg V.num (id_mass h s))
    have wh := width_next h
    have link := link_work (p := extendFloorBody) (padded_up w a)
      (mass_le (padded_up w a) (Nat.le_trans (padded_le w a _) cap))
    apply Work.enter
    apply t.L.R.R.node
    apply Work.use_of_seq_right_zero _ link
    by_cases lt : width h < a-s
    · have e := (t.R.minus m).out (congrArg V.num (show a-s-width h = a-(s+width h) by omega))
      have high := ((t.L.L.R.R.fork t.L.R.R.R).fork e).use
        (ih (s := s+width h) (by omega) (by omega) (by omega)).again
      exact m.lt t.R lt ((t.L.R.R.L.out (extendFloor_before w (by omega : s+width h ≤ a))).fork high) |>.weaken (by omega)
    · have low := ((t.L.L.R.L.fork t.L.R.R.L).fork t.R).use
        (ih lo (by omega) (by omega)).again
      exact m.ge t.R (by omega) (low.fork
        (t.L.L.R.R.out (extendFloor_after (h := h) w (by omega : a ≤ s+width h))))

theorem build_padded (w : List Nat) (hi : a ≤ width H) (cap : width H ≤ b.cap) (p : Code) :
    Work b p extendFloorCode (.pair (tab H 0 (score w a)) (.pair (.num H) (.num a)))
      (tab H 0 (padded w a)) (2*(H+1)) := by
  have t := Work.same b p (.pair (tab H 0 (score w a)) (.pair (.num H) (.num a)))
  have u := t.R.L.use (unit_work cap 0 p)
  exact (((t.L.fork u).fork t.R.R).seq
    (extendFloor_work w (Nat.zero_le a) (by omega : a ≤ 0+width H) (by omega) p)).weaken (by omega)

end RangeLIS

/-!
The row number is a distance from the index cut. Clamp extra rows
to the longest available suffix. A column is a reflected floor.
The unit continuation works on the same domain for every node.
-/

namespace RangeLIS

structure Strip where
  word : List Nat
  first : Nat
  last : Nat

def Strip.row (S : Strip) (x : Nat) := part S.word (max S.first (S.last-x)) S.last

def Strip.right (S : Strip) (x y : Nat) := padded (S.row x) y

def Strip.field (S : Strip) (N : Nat) (f : Curve) : FieldOfScores :=
  fun x y => priority N f (S.right x y)

variable {S : Strip} {N H l r a c t x y : Nat} {f : Curve} {T : V}

theorem Strip.append (S : Strip) {x X : Nat} (h : x ≤ X) :
    ∃ u, S.row X = u ++ S.row x := by
  by_cases le : S.first ≤ S.last
  · exact ⟨_, (part_split S.word
      (show max S.first (S.last-X) ≤ max S.first (S.last-x) by omega)
      (by omega : max S.first (S.last-x) ≤ S.last)).symm⟩
  · refine ⟨[],?_⟩
    simp [row,Nat.max_eq_left (by omega : S.last-X ≤ S.first),
      Nat.max_eq_left (by omega : S.last-x ≤ S.first)]

theorem Strip.contest (S : Strip) (N : Nat) (f : Curve) (lr : l < r) :
    Contest (S.field N f) l r := by
  refine ⟨lr,?_,?_,?_⟩
  · intro x X y Y le ht i j _ ij _
    obtain ⟨u,eq⟩ := S.append le
    have v := padded_rising u (S.row x) ht (N-1-j) (N-1-i) (by omega) (by omega)
    simp only [field,priority,reward,right,eq]
    omega
  · intro x y i _
    have := padded_step (S.row x) y (N-1-i)
    unfold field priority reward right
    omega
  · intro x X y Y i j k le _ ij jk _ lo hi
    obtain ⟨u,eq⟩ := S.append le
    let old := padded (S.row x) y
    let new := padded (u++S.row x) Y
    have v := padded_valley u (S.row x) Y y
      (old (N-1-j)+1) (new (N-1-j)) (N-1-k) (N-1-j) (N-1-i)
      (by omega) (by omega) (by omega)
    simp only [field,priority,reward,right,eq] at lo hi ⊢
    unfold old new at v
    omega

theorem Strip.oriented (S : Strip) (f : Curve) (lr : l < r) (rn : r ≤ width H) :
    Oriented (S.field (width H) f) S.right H l r := by
  intro b x X y Y D le view p
  obtain ⟨u,eq⟩ := S.append le
  have val : Valley 0 (S.right X Y) (S.right x y) := by
    unfold right
    rw [eq]
    exact padded_valley u (S.row x) _ _
  have h := S.contest (width H) f lr
  exact aim_work (padded_up _ _) (padded_up _ _) val (by omega) rn
    (h.wins X Y) (h.wins x y) view p

theorem Strip.zero (S : Strip) (hf : Up f) {d : Nat} (z : mass d l f = 0)
    (pos : 1 ≤ t) :
    Solves (S.field (width H) f) S.right H t l (l+width d) (.num l) := by
  have := width_pos d
  apply Solves.first _ _ (by omega) _ pos
  intro x y _ _ i mem
  have := mem.1
  have := mem.2
  have := hf (i+1) (l+width d) (by omega)
  have := hf i (i+1) (by omega)
  have := hf l i (by omega)
  have := hf l (l+1) (by omega)
  have := mass_add d l hf
  have g := padded_up (S.row x) y (width H-1-i) (width H-1-l) (by omega)
  unfold field priority reward right ranked
  rw [ite_eq_right (by omega : ¬ f i < f (i+1))]
  omega

theorem Strip.single (S : Strip) (f : Curve) (pos : 1 ≤ t) :
    Solves (S.field (width H) f) S.right H t l (l+width 0) (.num l) := by
  apply Solves.first _ _ (by simp) _ pos
  intro x y _ _ i mem
  rw [show i = l by unfold InBand at mem; rw [width_zero] at mem; omega]
  exact Nat.le_refl _

end RangeLIS

/-!
A probe for the activation searches. Compute the new right profile
and consult the two previously compiled immediate child tables.
-/

namespace RangeLIS
open Code

def stripV (H : Nat) (S : Strip) (v : V) := windowArgs H v S.first S.last

def spanV (d s : Nat) (f : Curve) :=
  V.pair (.pair (.num (width d)) (.num s)) (tab d s f)

def compileArgs (H k : Nat) (S : Strip) (v : V) (d s : Nat) (f : Curve) :=
  V.pair (spanV d s f) (.pair (.num k) (stripV H S v))

def pollArgs (H k : Nat) (S : Strip) (v : V) (d s : Nat) (f : Curve) (A B : V) :=
  V.pair (compileArgs H k S v d s f) (.pair A B)

def pollPrep : Code :=
  let span := arg.L.L.L
  let strip := arg.L.L.R.R
  let N := strip.L.L.R.L
  let x := arg.R.L
  let y := arg.R.R
  let start := strip.R.L.larger (strip.R.R.minus x)
  let g := (((strip.L.fork (start.fork strip.R.R))).fork y).seq profileCode
  let ext := (g.fork (strip.L.L.L.fork y)).seq extendFloorCode
  let data := span.L.fork (span.R.fork (N.fork ext))
  arg.L.R.fork (x.fork data)

def pollGet : Code :=
  let a := (arg.L.L.fork arg.R).seq consultCode
  let c := (arg.L.R.fork arg.R).seq consultCode
  (a.fork c).keep (.test ((arg.R.R.R.fork arg.L).seq duelCode) arg.L.R arg.L.L)

def pollCode := Code.seq pollPrep pollGet

def padCost (H : Nat) := searchCost H H + 2*(H+1)

def pollCost (H t : Nat) := padCost H + ((t+t)+duelCost H)

structure Supplied (b : Budget) (H : Nat) (S : Strip) (v : V) : Prop where
  capacity : width H + width H + width H + 1 ≤ b.cap
  order : S.first ≤ S.last
  size : S.word.length ≤ width H
  values : Bounded (width H) S.word
  paid : ∃ U, History b H S.word v S.first S.last U

variable {b b' : Budget} {H k d s N l r x y m e t : Nat} {S : Strip} {f : Curve}
  {A B v D : V} {P : FieldOfScores} {G : RightField} {p : Code}

theorem Supplied.hp (w : Supplied b H S v) : 2 ≤ b.cap := by
  have := w.capacity
  have := width_pos H
  omega

theorem Supplied.profile (w : Supplied b H S v) (x : Nat) (hi : y ≤ width H) (p : Code) :
    Work b p profileCode (profileArgs H v (max S.first (S.last-x)) S.last y)
      (tab H 0 (score (S.row x) y)) (searchCost H H) := by
  obtain ⟨U,j⟩ := w.paid
  have := w.capacity
  have := w.order
  exact (j.profile (by omega) w.size w.values (Nat.le_max_left _ _) (by omega) hi p).1

theorem poll_prep (w : Supplied b H S v) (x : Nat) (hy : y ≤ width H) (k d s : Nat) (f : Curve) (A B : V) (p : Code) :
    Work b p pollPrep (.pair (pollArgs H k S v d s f A B) (.pair (.num x) (.num y)))
      (.pair (.pair A B) (.pair (.num x) (scalesFor H d s f
        (S.right x y)))) (padCost H) := by
  have a := Work.same b p (.pair (pollArgs H k S v d s f A B) (.pair (.num x) (.num y)))
  have seg := a.L.L.L
  have st := a.L.L.R.R
  have n := st.L.L.R.L
  have start := st.R.L.larger (st.R.R.minus a.R.L)
  have g := ((st.L.fork (start.fork st.R.R)).fork a.R.R).use (w.profile x hy p)
  have ext := (g.fork (st.L.L.L.fork a.R.R)).seq
    (build_padded (S.row x) hy (by have := w.capacity; omega) p)
  exact (a.L.R.fork (a.R.L.fork (seg.L.fork (seg.R.fork (n.fork ext))))).weaken
    (by unfold padCost; omega)

theorem poll_get (lm : l < m) (mr : m < r) (hx : x < width H) (hy : y ≤ width H)
    (J : Judges b D (P x y) l r (duelCost H)) (view : Displays b H D (G x y))
    (first : Solves P G H t l m A) (second : Solves P G H t m r B) (p : Code) :
    Work b p pollGet (.pair (.pair A B) (.pair (.num x) D))
      (.num (leader P l r x y)) ((t+t)+duelCost H) := by
  let z := V.pair (.pair A B) (.pair (.num x) D)
  let i := leader P l m x y
  let j := leader P m r x y
  have q := Work.same b p z
  have u := (q.L.L.fork q.R).use
    (first b x y D hx hy (J.restrict (Nat.le_refl _) (Nat.le_of_lt mr)) view p)
  have v := (q.L.R.fork q.R).use
    (second b x y D hx hy (J.restrict (Nat.le_of_lt lm) (Nat.le_refl _)) view p)
  have iw : Wins (P x y) l m i := victor_ok _ lm
  have jw : Wins (P x y) m r j := victor_ok _ mr
  have eq : leader P l r x y = if P x y i < P x y j then j else i :=
    (victor_ok _ (Nat.lt_trans lm mr)).unique (iw.pick jw)
  have a := Work.same b p (.pair (.pair (.num i) (.num j)) z)
  obtain ⟨n,cmp,run⟩ := J i j ⟨iw.mem.1,Nat.lt_trans iw.mem.2 mr⟩
    ⟨Nat.le_trans (Nat.le_of_lt lm) jw.mem.1,jw.mem.2⟩ p
  have test := (a.R.R.R.fork a.L).use run
  rw [eq]
  split
  · rename_i yes
    exact (u.fork v).keep (test.yes (cmp.mpr yes) a.L.R)
  · rename_i no
    exact (u.fork v).keep (test.no (show n = 0 from
      Classical.byContradiction fun ne => no (cmp.mp ne)) a.L.L)

theorem poll_work (w : Supplied b H S v) (hf : Up f) (bound : f (width H) ≤ width H)
    (dim : d+1 ≤ H) (top : s+width (d+1) ≤ width H)
    (first : Solves (S.field (width H) f) S.right H t s (s+width d) A)
    (second : Solves (S.field (width H) f)
      S.right H t (s+width d) (s+width d+width d) B) (k : Nat) :
    Probes b pollCode (pollArgs H k S v (d+1) s f A B)
      (S.field (width H) f) s (s+width (d+1)) (width H) (pollCost H t) := by
  intro x y hx hy p
  have a := poll_prep w x hy k (d+1) s f A B p
  let g := S.right x y
  have fit : f (width H) + width H + g (width H) ≤ b.cap := by
    have := padded_le (S.row x) y (width H)
    have := w.capacity
    unfold g Strip.right
    omega
  have J : Judges b (scalesFor H (d+1) s f g)
      (S.field (width H) f x y) s (s+width (d+1)) (duelCost H) :=
    judges w.hp hf (padded_up _ _) fit dim top
  have eq : s+width d+width d = s+width (d+1) := by rw [width_next]; omega
  rw [eq] at second
  have := width_pos d
  exact a.seq (poll_get (by omega : s < s+width d) (by omega)
    hx hy J ⟨rfl,w.hp⟩ first second p)

end RangeLIS

/-!
Group the heights starting at the leaves. The first k heights
take one descent, the next k−1 take two, and so on. At every
height the group length plus the number of previous groups is k.
-/

namespace RangeLIS
open Code

def stride : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => if d ≤ k+1 then k+1 else stride k (d-(k+1))

def level (k d : Nat) := k - stride k d

structure GroupSize (H k : Nat) : Prop where
  pos : 0 < k
  bound : k ≤ H+1
  covers : 2*H ≤ k*(k+1)

variable {H k d t m h : Nat}

theorem stride_le (k d : Nat) : stride k d ≤ k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [stride]
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih _)

theorem stride_mono (k : Nat) (a : h ≤ d) : stride k d ≤ stride k h := by
  induction k generalizing h d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [stride,stride]
    split
    · rw [ite_eq_left (by omega : h ≤ k+1)]
      exact Nat.le_refl _
    · split
      · exact Nat.le_succ_of_le (stride_le ..)
      · exact ih (by omega)

theorem stride_smaller (a : 2*d ≤ (k+1)*(k+2)) : 2*(d-(k+1)) ≤ k*(k+1) := by
  rw [Nat.mul_comm (k+1) (k+2),Nat.add_mul k 2] at a
  omega

theorem stride_pos (p : 0 < k) (a : 2*d ≤ k*(k+1)) : 0 < stride k d := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [stride]
    split
    · omega
    · have small := stride_smaller a
      apply ih _ small
      by_cases e : k = 0
      · rw [e] at small
        omega
      omega

theorem stride_step (a : 2*d ≤ k*(k+1)) (p : 0 < h) (j : h+stride k d ≤ d) :
    stride k d < stride k h := by
  induction k generalizing h d with
  | zero => omega
  | succ k ih =>
    rw [stride] at j ⊢
    split at j
    · omega
    · rename_i bigger
      rw [ite_eq_right bigger,stride]
      split
      · exact Nat.lt_succ_of_le (stride_le ..)
      · exact ih (stride_smaller a) (by omega) (by omega)

theorem level_step (a : 2*d ≤ k*(k+1)) (p : 0 < h) (j : h+stride k d ≤ d) :
    level k h + 1 ≤ level k d := by
  have := stride_step a p j
  have := stride_le k h
  unfold level
  omega

theorem level_mono (k : Nat) (a : h ≤ d) : level k h ≤ level k d :=
  Nat.sub_le_sub_left (stride_mono k a) _

/-- The first m groups suffice if their total capacity covers d. -/
theorem level_bound (p : 0 < m) (a : 2*d ≤ m*(2*k+1-m)) : level k d + 1 ≤ m := by
  induction k generalizing d m with
  | zero => unfold level; omega
  | succ k ih =>
    rw [level,stride]
    split
    · omega
    · rename_i high
      have lim : m ≤ 2*k+1 := by
        by_cases e : m ≥ 2*k+3
        · rw [show 2*(k+1)+1-m=0 by omega,Nat.mul_zero] at a
          omega
        by_cases q : m = 2*k+2
        · rw [show 2*(k+1)+1-m=1 by omega,Nat.mul_one] at a
          omega
        omega
      have big : 1 < m := by
        by_cases e : m = 1
        · rw [e,Nat.one_mul] at a
          omega
        omega
      have eq : m*(2*(k+1)+1-m) = (m-1)*(2*k+1-(m-1)) + 2*(k+1) := by
        have s : 2*(k+1)+1-m = 2*k+1-(m-1)+1 := by omega
        rw [s,Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
        have := Nat.le_mul_of_pos_left (2*k+1-(m-1)) p
        omega
      rw [eq] at a
      have prev := ih (by omega : 0 < m-1) (by omega : 2*(d-(k+1)) ≤ (m-1)*(2*k+1-(m-1)))
      unfold level at prev
      omega

end RangeLIS

namespace RangeLIS
open Code

def measureBody : Code :=
  .test ((lit 1).less arg) (((arg.quot (lit 2)).seq .again).plus (lit 1)) (lit 0)

def strideBody : Code :=
  let next := (arg.L.minus (lit 1)).fork (arg.R.minus arg.L)
  .test arg.L (.test (arg.L.less arg.R) (next.seq .again) arg.L) (lit 0)

def strideCode := (arg.L.fork (arg.R.seq (.fn measureBody))).seq (.fn strideBody)

variable {b : Budget} {d k H : Nat}

theorem measure_work (hp : 2 ≤ b.cap) (cap : width d ≤ b.cap) (p : Code) :
    Work b p (.fn measureBody) (.num (width d)) (.num d) (d+1) := by
  induction d with
  | zero =>
    exact Work.enter ((Work.lit (by omega : 1 ≤ b.cap)).ge
      (Work.same b measureBody (.num (width 0))) (Nat.le_refl _) Work.zero)
  | succ d ih =>
    have le := width_mono (Nat.le_succ d)
    have lim : d+1 ≤ b.cap := Nat.le_trans (Nat.lt_two_pow_self (n := d)) (Nat.le_trans le cap)
    have a := Work.same b measureBody (.num (width (d+1)))
    have half := (a.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have next := half.use (ih (Nat.le_trans le cap)).again
    have one : 1 ≤ b.cap := by omega
    have inc := (next.fork (Work.lit one)).seq (Work.op .add)
    have eq : Op.add.apply b.cap (.pair (.num d) (.num 1)) = .num (d+1) :=
      congrArg V.num (Nat.min_eq_left lim)
    have more : 1 < width (d+1) := by rw [width_next]; have := width_pos d; omega
    exact Work.enter ((Work.lit one).lt a more (inc.out eq))

theorem stride_body_work (cap : 1 ≤ b.cap) (k d : Nat) (p : Code) :
    Work b p (.fn strideBody) (.pair (.num k) (.num d)) (.num (stride k d)) (k+1) := by
  induction k generalizing d with
  | zero =>
    exact Work.enter ((Work.same b strideBody (.pair (.num 0) (.num d))).L.iszero Work.zero)
  | succ k ih =>
    have a := Work.same b strideBody (.pair (.num (k+1)) (.num d))
    rw [stride]
    split
    · rename_i le
      exact (Work.enter (a.L.nz (Nat.succ_ne_zero _) (a.L.ge a.R le a.L))).weaken (by omega)
    · rename_i more
      have next := (a.L.minus (Work.lit cap)).fork (a.R.minus a.L)
      have call := next.use (ih (d-(k+1))).again
      exact Work.enter (a.L.nz (Nat.succ_ne_zero _) (a.L.lt a.R (by omega) call))

theorem stride_work (hp : 2 ≤ b.cap) (cap : width d ≤ b.cap) (limit : d ≤ H)
    (bound : k ≤ H+1) (p : Code) :
    Work b p strideCode (.pair (.num k) (.num (width d))) (.num (stride k d)) (2*(H+2)) := by
  have a := Work.same b p (.pair (.num k) (.num (width d)))
  have j := a.R.use (measure_work hp cap p)
  have run := (a.L.fork j).seq (stride_body_work (by omega) k d p)
  exact run.weaken (by omega)

end RangeLIS

/-! Each group of levels makes only two calls in smaller groups,
plus a quadratic toll for the guide search and comparison. -/

namespace RangeLIS

def toll (H : Nat) := 32*((H+2)*(H+2))

def levelsFee (H e : Nat) := toll H * (width e - 1) + 1

def price (H k d : Nat) := levelsFee H (level k d+1)

def lowerPrice (H k d : Nat) := levelsFee H (level k d)

variable {H k d u h t : Nat}

theorem toll_pos (H : Nat) : 1 ≤ toll H := by
  unfold toll
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

theorem price_pos (H k d : Nat) : 1 ≤ price H k d := Nat.succ_pos _
theorem lower_pos (H k d : Nat) : 1 ≤ lowerPrice H k d := Nat.succ_pos _

theorem fee_mono (H : Nat) (le : h ≤ d) : levelsFee H h ≤ levelsFee H d :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (width_mono le) 1)) _

theorem price_mono (H k : Nat) (le : h ≤ d) : price H k h ≤ price H k d :=
  fee_mono H (Nat.succ_le_succ (level_mono k le))

theorem price_group (fits : 2*d ≤ k*(k+1)) (pos : 0 < h) (le : h+stride k d ≤ d) :
    price H k h ≤ lowerPrice H k d := fee_mono H (level_step fits pos le)

theorem price_limit (hk : k ≤ H+1) (d : Nat) :
    routeCost H (lowerPrice H k d) (stride k d) ≤ price H k d := by
  have step := stride_le k d
  have base : H+2 ≤ (H+2)*(H+2) := Nat.le_mul_of_pos_right _ (by omega)
  have m := Nat.mul_le_mul (by omega : stride k d+1 ≤ H+2)
    (by unfold duelCost; omega : stride k d+2+duelCost H ≤ 9*(H+2))
  rw [show (H+2)*(9*(H+2)) = 9*((H+2)*(H+2)) by ac_rfl] at m
  have pay : walkSteps H (stride k d) + duelCost H + 2 ≤ toll H := by
    unfold walkSteps duelCost toll
    unfold duelCost at m
    omega
  have ar : width (level k d+1)-1 = (width (level k d)-1)+(width (level k d)-1)+1 := by
    rw [width_next]; have := width_pos (level k d); omega
  rw [routeCost,price,lowerPrice,levelsFee,levelsFee,ar,Nat.mul_add _ _ 1,
    Nat.mul_one,Nat.mul_add (toll H)]
  omega

end RangeLIS

/-! A compiled record includes links to the records just below it.
These links let later constructions skip a scheduled group of levels. -/

namespace RangeLIS

abbrev Located (S : Strip) (H : Nat) (f : Curve) (d s t : Nat) (T : V) :=
  Solves (S.field (width H) f) S.right H t s (s+width d) T

def trivialV (s : Nat) := V.pair (.num s) (.num 0)

/-- A nonempty stamp always comes from a legal row and column. -/
def Captured (G : RightField) (H : Nat) (W : V) :=
  W = .num 0 ∨ ∃ x y t, x < width H ∧ y ≤ width H ∧ W = beacon H t (G x y)

/-- Record exactly which compiled record lies at each guide terminal.
The first value is the number of guide levels still available. -/
inductive Stitched (P : FieldOfScores) (G : RightField) (l r H : Nat) :
    Nat → Nat → Nat → V → V → Prop
  | tip {u d s T data W i j} : (u = 0 ∨ data = .num 0) →
      Epoch P l r (width H) s (s+width d) i j →
      Witness P G l r H s (s+width d) W → Captured G H W →
      Stitched P G l r H u d s (.pair T data) (board i j (.num 0) (.pair W T))
  | fork {u d s T A B L R i j} : Epoch P l r (width H) s (s+width (d+1)) i j →
      Stitched P G l r H u d s A L → Stitched P G l r H u d (s+width d) B R →
      Stitched P G l r H (u+1) (d+1) s (.pair T (.pair A B)) (board i j (.pair L R) (.num 0))

inductive Compiled (S : Strip) (H k : Nat) (f : Curve) : Nat → Nat → V → Prop
  | direct {s d} : Located S H f d s 1 (.num s) →
      Compiled S H k f d s (trivialV s)
  | pair {d s T A B} : Located S H f (d+1) s (price H k (d+1)) (.pair (.num s) T) →
      Stitched (S.field (width H) f) S.right s (s+width (d+1)) H
        (stride k (d+1)) (d+1) s (.pair (.num 0) (.pair A B)) T →
      Compiled S H k f d s A → Compiled S H k f d (s+width d) B →
      Compiled S H k f (d+1) s (.pair (.pair (.num s) T) (.pair A B))

/-- Input to the construction of a single group. Only terminal solvers
must already be available. -/
inductive Linked (P : FieldOfScores) (G : RightField) (H t : Nat) : Nat → Nat → Nat → V → Prop
  | tip {u d s T data} : Solves P G H t s (s+width d) T →
      (u = 0 ∨ data = .num 0) →
      Linked P G H t u d s (.pair T data)
  | pair {u d s T A B} : Linked P G H t u d s A →
      Linked P G H t u d (s+width d) B →
      Linked P G H t (u+1) (d+1) s (.pair T (.pair A B))

variable {S : Strip} {H k d s u t h r : Nat} {f : Curve} {A B : V}

theorem Compiled.localSolver (a : Compiled S H k f d s A) :
    Located S H f d s (price H k d) A.left := by
  cases a with
  | direct ok => exact ok.raise (price_pos ..)
  | pair ok _ _ _ => exact ok

theorem Compiled.link (a : Compiled S H k f d s A)
    (fits : 2*h ≤ k*(k+1)) (depth : d+stride k h ≤ h+u) :
    Linked (S.field (width H) f) S.right H (lowerPrice H k h) u d s A := by
  induction a generalizing u with
  | direct ok => exact .tip (ok.raise (lower_pos ..)) (.inr rfl)
  | @pair d s T A B ok _ _ _ il ir =>
    cases u with
    | zero =>
      exact .tip (ok.raise (price_group fits (Nat.succ_pos _) depth)) (.inl rfl)
    | succ u =>
      exact .pair (il (by omega)) (ir (by omega))

theorem linked_root (kp : 0 < k) (fits : 2*(d+1) ≤ k*(k+1))
    (left : Compiled S H k f d s A) (right : Compiled S H k f d (s+width d) B) :
    Linked (S.field (width H) f) S.right H (lowerPrice H k (d+1))
      (stride k (d+1)) (d+1) s (.pair (.num 0) (.pair A B)) := by
  have pos := stride_pos kp fits
  cases eq : stride k (d+1) with
  | zero => omega
  | succ u =>
    exact .pair (left.link fits (by omega)) (right.link fits (by omega))

end RangeLIS

/-! At the last active row, recover the first column with winner
below the upper endpoint of the block. Store the split and a handle
for the complete right jump tree at that query. -/

namespace RangeLIS
open Code

def beaconCode := pollCode.fork pollPrep.R.R.R.R.R

def Produces (b : Budget) (ctx : V) (P : FieldOfScores) (G : RightField)
    (l r H t : Nat) :=
  ∀ x y, x < width H → y ≤ width H → ∀ p,
    Work b p beaconCode (.pair ctx (.pair (.num x) (.num y)))
      (beacon H (leader P l r x y) (G x y)) (t+t)

def captureCode :=
  let y := (arg.fork ((lit 0).fork arg.L.L.R)).seq (bisectCode (acrossCheck pollCode))
  (arg.L.L.L.fork (arg.R.fork y)).seq beaconCode

def stampCode : Code :=
  let last := (arg.R.fork (arg.L.R.minus (lit 1))).seq captureCode
  .test (arg.L.L.less arg.L.R) last (lit 0)

def stampCost (H e : Nat) := bisectCost (H+1) e + (e+e)

variable {b : Budget} {ctx v A B : V} {P : FieldOfScores} {G : RightField}
  {l r H k s d t u a c i j : Nat} {f : Curve} {S : Strip}

theorem produces (w : Supplied b H S v)
    (pr : Probes b pollCode (pollArgs H k S v d s f A B)
      (S.field (width H) f) s (s+width d) (width H) (pollCost H t)) :
    Produces b (pollArgs H k S v d s f A B) (S.field (width H) f)
      S.right s (s+width d) H (pollCost H t) := by
  intro x y hx hy p
  have g := (poll_prep w x hy k d s f A B p).R.R.R.R.R
  exact (pr x y hx hy p).fork (g.weaken (Nat.le_add_right (padCost H) ((t+t)+duelCost H)))

theorem stamp_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (h : Contest P l r)
    (pr : Probes b pollCode ctx P l r (width H) t) (stored : Produces b ctx P G l r H t)
    (ep : Epoch P l r (width H) a c i j) (bound : j ≤ width H) (p : Code) :
    ∃ W, Witness P G l r H a c W ∧ Captured G H W ∧
      Work b p stampCode (.pair (.pair (.num i) (.num j)) (epochArgs ctx (width H) a c))
        W (stampCost H t) := by
  let argV := epochArgs ctx (width H) a c
  have e := Work.same b p (.pair (.pair (.num i) (.num j)) argV)
  by_cases good : i < j
  · have row : j-1 < width H := by omega
    have live := (ep (j-1) row).mp ⟨by omega,by omega⟩
    have reach := h.active_reach live
    obtain ⟨y,fst,run⟩ := across_work hp cap h pr row a c p
    have hit : InBand a c (leader P l r (j-1) y) :=
      ⟨Nat.le_of_not_lt (fun low => (h.active_test reach fst).mp low live),Contest.first_inside reach fst⟩
    have m := Work.same b p (.pair argV (.num (j-1)))
    have col := (m.fork (Work.zero.fork m.L.L.R)).use run
    have z := (m.L.L.L.fork (m.R.fork col)).seq (stored _ _ row fst.stop p)
    have u := e.R.fork (e.L.R.minus (Work.lit (by omega : 1 ≤ b.cap)))
    simp only [Nat.zero_add] at z
    refine ⟨_,?_,.inr ⟨_,_,_,row,fst.stop,rfl⟩,e.L.L.lt e.L.R good (u.use z)⟩
    intro x hx active
    have := ((ep x hx).mpr active).2
    exact ⟨j-1,y,by omega,hit,rfl⟩
  · refine ⟨.num 0,?_,.inl rfl,e.L.L.ge e.L.R (by omega) (Work.zero.weaken (Nat.zero_le _))⟩
    intro x hx active
    obtain ⟨_,_⟩ := (ep x hx).mpr active
    omega

end RangeLIS
