module

public import RangeLIS.Ranking

@[expose] public section

/-!
Comparing arbitrary subintervals by means of ranks on whole groups of children.
-/

namespace RangeLIS.Fast
open Code

/-! Logical lexicographic keys for the jump sequences. -/

def jumps (f : Curve) (a : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => jump f a :: jumps f (a+1) d

def slice (f : Curve) (l r : Nat) := jumps f l (r-l)

variable {f g : Curve} {a c d h i j k r v : Nat} {z : V}

theorem jumps_eq (a d : Nat) : jumps f a d = jumps g a d ↔
    ∀ i, a ≤ i → i < a+d → jump f i = jump g i := by
  induction d generalizing a with
  | zero => simp only [jumps]; exact ⟨fun _ _ _ _ => by omega,fun _ => True.intro⟩
  | succ d ih =>
    rw [jumps,jumps,List.cons.injEq,ih]
    constructor
    · rintro ⟨e,u⟩ i ai hi
      rcases Nat.eq_or_lt_of_le ai with rfl|lt
      · exact e
      exact u _ lt (by omega)
    · intro t
      exact ⟨t _ (Nat.le_refl _) (by omega),fun i _ _ => t i (by omega) (by omega)⟩

theorem jumps_lt (mem : a ≤ j) (lt : j < a+d)
    (eq : ∀ i, a ≤ i → i < j → jump f i = jump g i) (low : jump f j < jump g j) :
    jumps f a d < jumps g a d := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    rw [jumps,jumps]
    rcases Nat.eq_or_lt_of_le mem with rfl|gt
    · exact List.Lex.rel low
    · rw [eq _ (Nat.le_refl _) gt]
      exact List.Lex.cons (ih gt (by omega) fun i _ _ => eq i (by omega) (by omega))

theorem alike_jumps (hf : Up f) (hg : Up g) (eq : Alike f g a c) (i : Nat)
    (lo : a ≤ i) (hi : i < c) : jump f i = jump g i := by
  have := eq i lo (by omega)
  have := eq (i+1) (by omega) hi
  have := hf _ _ (Nat.le_succ i)
  have := hg _ _ (Nat.le_succ i)
  unfold jump
  omega

theorem flag_less (hf : Up f) (hg : Up g) (u : CompareJumps f g a c z) :
    z.left.read ≠ 0 ↔ slice f a c < slice g a c := by
  cases u with
  | flat eq =>
    have same : slice f a c = slice g a c := (jumps_eq ..).mpr
      (fun i l h => alike_jumps hf hg eq i l (by omega))
    rw [same]
    exact ⟨fun e => False.elim (e rfl),fun lt => False.elim (List.lt_irrefl _ lt)⟩
  | @diff j v lo hi eq ne sign =>
    have ea := eq _ lo (Nat.le_refl _)
    have := hf j (j+1) (Nat.le_succ j)
    have := hg j (j+1) (Nat.le_succ j)
    change v ≠ 0 ↔ _
    constructor
    · intro nz
      have := sign.mp nz
      exact jumps_lt lo (by omega) (alike_jumps hf hg eq) (by unfold jump; omega)
    · intro lt
      apply sign.mpr
      by_cases small : f (j+1) + g a < g (j+1) + f a
      · exact small
      have rev : slice g a c < slice f a c :=
        jumps_lt lo (by omega) (fun i l h => (alike_jumps hf hg eq i l h).symm)
          (by unfold jump; omega)
      exact False.elim ((List.lt_asymm lt) rev)

theorem same_tab (hf : Up f) (hg : Up g) :
    tab h 0 f = tab h 0 g ↔ jumps f 0 (width h) = jumps g 0 (width h) := by
  rw [jumps_eq]
  constructor
  · intro eq
    exact alike_jumps hf hg (alike_of_tab hf hg eq)
  · intro eq
    exact tab_jumps hf hg (fun i hi => eq _ (Nat.zero_le _) (by omega))

theorem jumped_slice (hf : Up f) (hg : Up g) (h : CompareJumps f g a c z)
    (ac : a ≤ c) :
    z = .num 0 ↔ slice f a c = slice g a c := by
  cases h with
  | flat eq =>
    exact ⟨fun _ => (jumps_eq ..).mpr (fun i l u => alike_jumps hf hg eq i l (by omega)),fun _ => rfl⟩
  | @diff j v lo hi eq ne sign =>
    refine ⟨by intro u; contradiction,?_⟩
    intro e
    have u := (jumps_eq ..).mp e j lo (by omega)
    have := eq _ lo (Nat.le_refl _)
    have := hf j (j+1) (Nat.le_succ j)
    have := hg j (j+1) (Nat.le_succ j)
    unfold jump at u
    omega

def shifted (f : Curve) (s : Nat) : Curve := fun i => f (s+i)

theorem shifted_up (hf : Up f) (s : Nat) : Up (shifted f s) :=
  fun _ _ l => hf _ _ (Nat.add_le_add_left l _)

theorem tab_shift (f : Curve) (d s t : Nat) : tab d t (shifted f s) = tab d (s+t) f := by
  induction d generalizing t with
  | zero => simp [tab,mass,shifted,Nat.add_assoc]
  | succ d ih => rw [tab,tab,ih,ih]; simp [mass,shifted,Nat.add_assoc]

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! To compare a finite interval during preparation, flatten both
curves after its right endpoint and use the suffix comparator. -/

def flatAfter (f : Curve) (k : Nat) : Curve := fun x => f (min x k)

def cutWordInput (h s k : Nat) (f : Curve) :=
  V.pair (.pair (tab h s f) (tab h s (fun _ => 0))) (.pair (.num (k-s)) (.num (width h)))

def cutWordBody : Code :=
  let x := arg.L.L
  let z := arg.L.R
  let i := arg.R.L
  let m := arg.R.R.quot (lit 2)
  let lo := ((x.R.L.fork z.R.L).fork (i.fork m)).seq .again
  let hi := ((x.R.R.fork z.R.R).fork ((i.minus m).fork m)).seq .again
  let join : Code := .test (m.less i) (x.R.L.fork hi) (lo.fork z.R.R)
  .test x.R.tag (join.seq linkCode) (.test i x z)

def cutWord : Code :=
  let pair := arg.L.fork (arg.R.L.seq zerosCode)
  (pair.fork arg.R.R).seq (.fn cutWordBody)

variable {b : Budget} {f g : Curve} {k h i j d s a : Nat} {z : V}

theorem flat_up (hf : Up f) (k : Nat) : Up (flatAfter f k) :=
  fun _ _ l => hf _ _ (show min _ k ≤ min _ k by omega)

theorem flat_low (f : Curve) (le : s+width h ≤ k) :
    tab h s f = tab h s (flatAfter f k) :=
  tab_congr fun x _ hi => by rw [flatAfter,Nat.min_eq_left (by omega)]

theorem flat_high (hf : Up f) (h : Nat) (le : k ≤ s) :
    tab h s (fun _ => 0) = tab h s (flatAfter f k) := by
  apply tab_jumps (fun _ _ _ => Nat.le_refl 0) (flat_up hf k)
  intro i hi
  simp [jump,flatAfter,Nat.min_eq_right (by omega : k ≤ s+i+1),Nat.min_eq_right (by omega : k ≤ s+i)]

theorem clipRun (hf : Up f) (lim : mass h s f ≤ b.cap) (hp : 2 ≤ b.cap)
    (lo : s ≤ k) (hi : k ≤ s+width h) (p : Code) :
    Work b p (.fn cutWordBody) (cutWordInput h s k f) (tab h s (flatAfter f k)) (h+1) := by
  induction h generalizing s with
  | zero =>
    have t := Work.same b cutWordBody (cutWordInput 0 s k f)
    have wh := width_zero
    apply Work.enter
    apply t.L.L.R.atom
    by_cases lt : s < k
    · exact t.R.L.nz (by omega) (t.L.L.out (flat_low f (by omega)))
    · have e := t.R.L.out (congrArg V.num (show k-s=0 by omega))
      exact e.iszero (t.L.R.out (flat_high hf _ (by omega)))
  | succ h ih =>
    have t := Work.same b cutWordBody (cutWordInput (h+1) s k f)
    have mid := (t.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
    have wh := width_next h
    have top : mass (h+1) s (flatAfter f k) ≤ b.cap := by
      unfold mass flatAfter
      rw [Nat.min_eq_right hi,Nat.min_eq_left lo]
      have := hf k _ hi
      unfold mass at lim
      omega
    rw [mass_next _ _ hf] at lim
    have link := link_work (p := cutWordBody) (flat_up hf k) top
    apply Work.enter
    apply t.L.L.R.node
    apply Work.use_of_seq_right_zero _ link
    by_cases lt : width h < k-s
    · have e := (t.R.L.minus mid).out (congrArg V.num (show k-s-width h = k-(s+width h) by omega))
      have high := ((t.L.L.R.R.fork t.L.R.R.R).fork (e.fork mid)).use
        (ih (s := s+width h) (by omega) (by omega) (by omega)).again
      exact (mid.lt t.R.L lt ((t.L.L.R.L.out (flat_low f (by omega : s+width h ≤ k))).fork high)).weaken
        (by omega)
    · have low := ((t.L.L.R.L.fork t.L.R.R.L).fork (t.R.L.fork mid)).use
        (ih (by omega) lo (by omega)).again
      exact mid.ge t.R.L (by omega) (low.fork
        (t.L.R.R.R.out (flat_high hf h (by omega : k ≤ s+width h))))

theorem clipWord (hf : Up f) (lim : mass h 0 f ≤ b.cap) (hp : 2 ≤ b.cap)
    (hi : k ≤ width h) (p : Code) :
    Work b p cutWord (.pair (tab h 0 f) (.pair (.num h) (.pair (.num k) (.num (width h)))))
      (tab h 0 (flatAfter f k)) (2*(h+1)) := by
  have t := Work.same b p (V.pair (tab h 0 f) (.pair (.num h) (.pair (.num k) (.num (width h)))))
  have u := t.R.L.use (zeros_work b p (by omega) h 0)
  have a := clipRun hf lim hp (Nat.zero_le k) (by omega : k ≤ 0+width h) p
  rw [cutWordInput,Nat.sub_zero] at a
  exact (((t.L.fork u).fork t.R.R).seq a).weaken (by omega)

theorem restrictFlat (le : a ≤ k) (hi : k ≤ d)
    (c : CompareJumps (flatAfter f k) (flatAfter g k) a d z) : CompareJumps f g a k z := by
  have l : ∀ u, a ≤ u → u ≤ k → Alike (flatAfter f k) (flatAfter g k) a u → Alike f g a u := by
    intro u lo hi e i ai iu
    have h := e i ai iu
    simp only [flatAfter,Nat.min_eq_left le,Nat.min_eq_left (by omega : i ≤ k)] at h
    exact h
  cases c with
  | flat eq => exact .flat (l k le (Nat.le_refl _) fun i _ _ => eq i (by omega) (by omega))
  | @diff j v lo endp eq ne sign =>
    have jk : j < k := by
      by_cases bad : k ≤ j
      · have r := eq j lo (Nat.le_refl _)
        simp only [flatAfter,Nat.min_eq_right bad,Nat.min_eq_right (by omega : k ≤ j+1)] at r ne
        exact False.elim (ne r)
      omega
    simp only [flatAfter,Nat.min_eq_left le,Nat.min_eq_left (by omega : j+1 ≤ k)] at ne sign
    exact .diff lo jk (l j lo (by omega) eq) ne sign

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-- A handle for an aligned jump tree together with its interpretation.
The height and a common bound on the mass are parameters. -/
structure StripWord (h M : Nat) where
  curve : Curve
  mono : Up curve
  bound : mass h 0 curve ≤ M

def StripWord.name {h M : Nat} (a : StripWord h M) := tab h 0 a.curve

def orderCtx (h l r : Nat) := V.pair (.num l) (.pair (.num h) (.pair (.num r) (.num (width h))))

def orderKeys (h M l r : Nat) : Keys (StripWord h M) :=
  ⟨fun x => slice x.curve l r,StripWord.name⟩

def clippedScan : Code :=
  let cut := fun a : Code => (a.fork arg.L.R).seq cutWord
  let pair := (cut arg.R.L).fork (cut arg.R.R)
  (pair.fork (arg.L.L.fork arg.L.R.R.R)).seq jumpScanCode

def orderCmp : Code := clippedScan.L
def orderTime (h : Nat) := 8*(h+1)

variable {b : Budget} {h M l r d m i j : Nat} {x y : StripWord h M} {p : Code}
  {xs : List (StripWord h M)} {v z : V}

theorem clippedRun (lo : l ≤ r) (hi : r ≤ width h) (hp : 2 ≤ b.cap) (cap : M ≤ b.cap)
    (x y : StripWord h M) (p : Code) :
    ∃ z, CompareJumps x.curve y.curve l r z ∧ Work b p clippedScan
      (.pair (orderCtx h l r) (.pair x.name y.name)) z (orderTime h) := by
  have a := clipWord x.mono (Nat.le_trans x.bound cap) hp hi p
  have c := clipWord y.mono (Nat.le_trans y.bound cap) hp hi p
  obtain ⟨z,eq,w⟩ := jump_scan_work hp (flat_up x.mono r) (flat_up y.mono r)
    (Nat.le_trans lo hi) 0 p
  rw [Nat.zero_add,Nat.zero_add] at eq
  have e := Work.same b p (V.pair (orderCtx h l r) (.pair x.name y.name))
  have u := (e.R.L.fork e.L.R).use a
  have t := (e.R.R.fork e.L.R).use c
  have := scan_upper h l z
  exact ⟨_,restrictFlat lo hi eq,Work.weaken (((u.fork t).fork (e.L.L.fork e.L.R.R.R)).seq w)
    (by unfold orderTime; omega)⟩

theorem canOrder (lo : l ≤ r) (hi : r ≤ width h) (hp : 2 ≤ b.cap) (cap : M ≤ b.cap) :
    CanCompare b orderCmp (orderCtx h l r) (orderKeys h M l r) (orderTime h) := by
  intro x y p
  obtain ⟨z,c,w⟩ := clippedRun lo hi hp cap x y p
  have h' := flag_less x.mono y.mono c
  cases c with
  | flat => exact ⟨0,h',w.L⟩
  | @diff j t => exact ⟨t,h',w.L⟩

def rankDuel : Code :=
  let a := arg.L.L
  let c := arg.L.R
  .test (a.equal c) (lit 0) (((a.fork c).seq (.fn smallerBody)).fork (lit 0))

def compareRank : Code :=
  let seek := fun u : Code => (arg.L.fork u).seq (seekRank orderCmp)
  ((seek arg.R.L).fork (seek arg.R.R)).keep rankDuel

theorem rankDuelRun (pos : 0 < m) (u : i < m^d) (w : j < m^d)
    (hv : v = .num 0 ↔ i = j) (hl : v.left.read ≠ 0 ↔ i < j)
    (hc : CompareJumps x.curve y.curve l r v) (z : V) (p : Code) :
    ∃ t, CompareJumps x.curve y.curve l r t ∧
      Work b p rankDuel (.pair (.pair (digits m d i) (digits m d j)) z) t (d+1) := by
  have a := Work.same b p (V.pair (.pair (digits m d i) (digits m d j)) z)
  cases hc with
  | flat eq =>
    rw [hv.mp rfl] at a ⊢
    exact ⟨_,.flat eq,(a.L.L.equal a.L.R rfl Work.zero).weaken (Nat.zero_le _)⟩
  | @diff s t lo hi eq ne sign =>
    have neq : digits m d i ≠ digits m d j :=
      fun e => V.noConfusion (hv.mpr (digits_unique pos u w e))
    obtain ⟨k,lt,run⟩ := smallerDigits (b := b) pos u w p
    refine ⟨flagV k,.diff lo hi eq ne (lt.trans (hl.symm.trans sign)),?_⟩
    exact a.L.L.different a.L.R neq (((a.L.L.fork a.L.R).use run).fork Work.zero)

theorem fastOrder (ready : Ranked b orderCmp (orderKeys h M l r) xs m d z)
    (hp : 2 ≤ b.cap) (cap : M ≤ b.cap) (pos : 0 < m) (lo : l ≤ r) (hi : r ≤ width h)
    (hx : x ∈ xs) (hy : y ∈ xs) (p : Code) :
    ∃ t, CompareJumps x.curve y.curve l r t ∧ Work b p compareRank
      (.pair z (.pair x.name y.name)) t (d+1) := by
  obtain ⟨ρ,fit,a,run⟩ := ready.order
  obtain ⟨v,c,_⟩ := clippedRun lo hi hp cap x y p
  have hv : v = .num 0 ↔ ρ x = ρ y := by
    rw [jumped_slice x.mono y.mono c lo]
    have e : ρ x < ρ y ↔ slice x.curve l r < slice y.curve l r := a _ hx _ hy
    have g : ρ y < ρ x ↔ slice y.curve l r < slice x.curve l r := a _ hy _ hx
    constructor
    · intro eq
      rw [eq] at e g
      have none := List.lt_irrefl (slice y.curve l r)
      exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => none (g.mp lt)) (Nat.le_of_not_gt fun lt => none (e.mp lt))
    · intro eq
      exact List.le_antisymm (List.not_lt.mp (fun l => by have := g.mpr l; omega))
        (List.not_lt.mp (fun l => by have := e.mpr l; omega))
  have hl := (flag_less x.mono y.mono c).trans (a _ hx _ hy).symm
  let w := V.pair z (.pair x.name y.name)
  obtain ⟨t,eq,r⟩ := rankDuelRun (b := b) (x := x) (y := y) pos (fit _ hx) (fit _ hy) hv hl c w p
  have k := Work.same b p w
  have calls := ((k.L.fork k.R.L).use (run _ hx p)).fork ((k.L.fork k.R.R).use (run _ hy p))
  exact ⟨t,eq,(calls.keep r).weaken (by omega)⟩

end RangeLIS.Fast

/-! At height h use every interval of the top u levels' bottom
children. The children have width step h u. -/

namespace RangeLIS.Fast
open Code

def step (h u : Nat) := width (h-u)
def aligned (D p : Nat) := ∃ i, i*D = p
def baseAt (D a : Nat) := a/D*D
def levelCount (h u : Nat) := h/u+1

variable {h u D a c p i j n : Nat}

theorem step_pos (h u : Nat) : 0 < step h u := width_pos _

theorem step_full (h u : Nat) : width (min h u) * step h u = width h := by
  unfold step width
  rw [← Nat.pow_add,show min h u + (h-u) = h by omega]

theorem zero_aligned (D : Nat) : aligned D 0 := ⟨0,Nat.zero_mul _⟩

theorem end_aligned (h u : Nat) : aligned (step h u) (width h) := ⟨_,step_full ..⟩

theorem aligned.all (p : Nat) (eq : D = 1) : aligned D p := ⟨p,by rw [eq,Nat.mul_one]⟩

theorem aligned.add (x : aligned D p) : aligned D (p+D) := by
  obtain ⟨k,rfl⟩ := x
  exact ⟨k+1,Nat.succ_mul ..⟩

theorem aligned.next (l : aligned D a) (r : aligned D c) (lt : a < c) : a+D ≤ c := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := r
  have k : i < j := Nat.lt_of_not_le fun e => Nat.not_le.mpr lt (Nat.mul_le_mul_right D e)
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right D k

theorem at_bounds (pos : 0 < D) (a : Nat) :
    aligned D (baseAt D a) ∧ baseAt D a ≤ a ∧ a < baseAt D a + D := by
  have k := Nat.lt_mul_div_succ a pos
  rw [Nat.mul_succ,Nat.mul_comm D (a/D)] at k
  exact ⟨⟨_,rfl⟩,Nat.div_mul_le_self ..,k⟩

theorem at_together (_pos : 0 < D) (ac : a < c) :
    baseAt D a ≤ baseAt D (c-1) :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

theorem count_fewer (pos : 0 < u) (more : u < h) :
    levelCount (h-u) u + 1 = levelCount h u := by
  have a : u ≤ h := by omega
  have v := Nat.add_div_right (h-u) pos
  rw [Nat.sub_add_cancel a] at v
  unfold levelCount
  rw [v]

/-- Each partial boundary costs one descent per level. A complete
interval is answered at once. -/
def ends (w a c : Nat) := (if a = 0 then 0 else 1) + (if c = w then 0 else 1)
def travel (d w a c : Nat) := 1 + (3*d)*ends w a c
def compareCost (d h u a c : Nat) := (d+2)*travel (levelCount h u) (width h) a c

theorem ends_le (w a c : Nat) : ends w a c ≤ 2 := by unfold ends; split <;> split <;> omega

theorem ends_pos (incomplete : ¬ (a = 0 ∧ c = n)) : 1 ≤ ends n a c := by
  unfold ends
  split <;> split <;> omega

theorem one_end {w : Nat} (lo : p ≤ a) (hi : c ≤ p+D) (top : p+D ≤ w) :
    ends D (a-p) (c-p) ≤ ends w a c := by
  unfold ends
  split <;> split <;> split <;> split <;> omega

theorem two_ends {q w : Nat} (lo : p ≤ a) (hi : q < c) (le : c ≤ q+D) (top : q+D ≤ w) (pos : 0 < D) :
    ends D (a-p) D + ends D 0 (c-q) ≤ ends w a c := by
  unfold ends
  simp only [ite_true]
  split <;> split <;> split <;> split <;> omega

theorem travel_one {w d b z : Nat} (pos : 1 ≤ ends w a c)
    (le : ends D b z ≤ ends w a c) :
    travel d D b z + 1 ≤ travel (d+1) w a c := by
  have := Nat.mul_le_mul_left (3*d) le
  simp only [travel,Nat.mul_succ 3,Nat.add_mul]
  omega

theorem travel_two {w d b z : Nat} (pos : 1 ≤ ends w a c)
    (le : ends D b D + ends D 0 z ≤ ends w a c) :
    travel d D b D + travel d D 0 z + 2 ≤ travel (d+1) w a c := by
  have k := Nat.mul_le_mul_left (3*d) le
  rw [Nat.mul_add] at k
  simp only [travel,Nat.mul_succ 3,Nat.add_mul]
  omega

theorem travel_hi (d w a c : Nat) : travel d w a c ≤ 6*d+1 := by
  have := Nat.mul_le_mul_left (3*d) (ends_le w a c)
  unfold travel
  omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! At a single scale, stored ranks compare whole child ranges.
Child access advances an entire group of levels in one cached call. -/

def scale (h u : Nat) := V.pair (.num (width h)) (.num (step h u))

def page (h m d : Nat) (xs : V) := V.pair (.num h) (.pair (.pair (.num m) (.num d)) xs)

def layer (h u : Nat) (U T : V) := V.pair (scale h u) (.pair U T)

def tableArgs (h : Nat) (T : V) (f g : Curve) (a c : Nat) :=
  V.pair (.pair (tab h 0 f) (tab h 0 g)) (.pair (.pair (.num a) (.num c)) T)

def selectRankData : Code :=
  let U := arg.R.R.R.L
  let test := arg.R.L.L.fork (U.L.fork (arg.R.L.R.fork arg.R.R.L.L))
  (test.fork U.R.L).fork U.R.R

def byRank : Code :=
  (((selectRankData.seq (rankSetup orderCmp)).fork arg.L)).seq compareRank

def pullBody : Code :=
  let m := arg.R.L.L.quot (lit 2)
  let when := arg.R.L.R
  let p := arg.R.R
  let take := fun a z => (a.fork ((m.fork when).fork z)).seq .again
  .test (when.less arg.R.L.L) (.test (p.less m) (take arg.L.R.L p)
    (take arg.L.R.R (p.minus m))) arg.L

def pull := Code.fn pullBody

def partArgs (x : V) (h u p : Nat) := V.pair x (.pair (scale h u) (.num p))

def Direct (b : Budget) (u d h : Nat) (U : V) (f g : Curve) :=
  ∀ a c, a ≤ c → c ≤ width h → aligned (step h u) a → aligned (step h u) c → ∀ p T,
    ∃ z, CompareJumps f g a c z ∧
    Work b p byRank (tableArgs h (layer h u U T) f g a c) z (d+1)

def QuickChild (b : Budget) (h u : Nat) (f : Curve) :=
  ∀ i, aligned (step h u) i → i+step h u ≤ width h → ∀ p,
    Wire b p pull (partArgs (tab h 0 f) h u i) (tab (h-u) 0 (shifted f i))

inductive Across (b : Budget) (u d : Nat) : Nat → V → Curve → Curve → Prop
  | last {h U T f g} : h ≤ u → Direct b u d h U f g →
      Across b u d h (layer h u U T) f g
  | more {h U T f g} : u < h → Direct b u d h U f g →
      QuickChild b h u f → QuickChild b h u g →
      (∀ i, aligned (step h u) i → i+step h u ≤ width h →
        Across b u d (h-u) T (shifted f i) (shifted g i)) →
      Across b u d h (layer h u U T) f g

variable {b : Budget} {h u d a c i j k D : Nat} {U T z : V} {f g : Curve} {p : Code}

theorem rankWork {M m : Nat} {xs : List (StripWord h M)} {x y : StripWord h M}
    (hp : 2 ≤ b.cap) (cap : M ≤ b.cap) (pos : 0 < m) (hx : x ∈ xs) (hy : y ∈ xs)
    (call : ∀ a c, a ≤ c → c ≤ width h → aligned (step h u) a → aligned (step h u) c →
      ∃ v, Ranked b orderCmp (orderKeys h M a c) xs m d v ∧ ∀ p,
      Wire b p (rankSetup orderCmp) (rankedArgs (orderKeys h M a c) (orderCtx h a c) m d xs) v) :
    Direct b u d h (page h m d (line StripWord.name xs)) x.curve y.curve := by
  intro a c lo hi aa ac p t
  obtain ⟨v,order,cache⟩ := call _ _ lo hi aa ac
  obtain ⟨z,hc,run⟩ := fastOrder order hp cap pos lo hi hx hy p
  let w := tableArgs h (layer h u (page h m d (line StripWord.name xs)) t) x.curve y.curve a c
  have e := Work.same b p w
  have l := e.R.R.R.L
  have cmp := e.R.L.L.fork (l.L.fork (e.R.L.R.fork e.R.R.L.L))
  have first := ((cmp.fork l.R.L).fork l.R.R).use (cache p)
  exact ⟨z,hc,(first.fork e.L).use run⟩

theorem shift_cmp (le : i ≤ a) (hi : i ≤ c)
    (t : CompareJumps (shifted f i) (shifted g i) (a-i) (c-i) z) :
    CompareJumps f g a c z := by
  have e : ∀ k, Alike (shifted f i) (shifted g i) (a-i) k → Alike f g a (i+k) := by
    intro k h j hj jc
    have e := h (j-i) (by omega) (by omega)
    simp only [shifted,Nat.add_sub_of_le le,Nat.add_sub_of_le (by omega : i ≤ j)] at e
    exact e
  cases t with
  | flat v =>
    have eq := e _ v
    rw [Nat.add_sub_of_le hi] at eq
    exact .flat eq
  | @diff j v lo r q ne sign =>
    simp only [shifted,Nat.add_sub_of_le le,←Nat.add_assoc] at ne sign
    exact .diff (j := i+j) (by omega) (by omega) (e j q) ne sign

theorem CompareAppend {q r : Code} {x : V} {v t : Nat}
    (first : CompareJumps f g a i z) (before : Work b p q x z v)
    (ac : a ≤ i) (ic : i ≤ c)
    (next : ∃ z, CompareJumps f g i c z ∧ Work b p r x z t) :
    ∃ y, CompareJumps f g a c y ∧ Work b p (.test q.tag q r) x y (v+t) := by
  cases first with
  | @diff j u lo hi eq ne sign =>
    have a' : CompareJumps f g a i (flagV u) := .diff lo hi eq ne sign
    obtain ⟨K,len,w⟩ := before.share
    exact ⟨_,a'.extend ic,Work.weaken (Work.pay (b := b) K (w.node w)) (by omega)⟩
  | flat eq =>
    obtain ⟨y,v,w⟩ := next
    exact ⟨_,v.prepend ac eq,Work.weaken ((before.seq (Work.op .isPair)).no rfl w) (by omega)⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def low := arg.R.L.L
def high := arg.R.L.R
def extent := arg.R.R.L.L
def unit := arg.R.R.L.R
def first := (low.quot unit).times unit
def last := ((high.minus (lit 1)).quot unit).times unit
def afterFirst := first.plus unit

def continueTest : Code :=
  .test ((lit 1).less unit) (.test low (lit 1) (high.less extent)) (lit 0)

def descend (idx start stop : Code) : Code :=
  let go := fun v : Code => (v.fork (arg.R.R.L.fork idx)).seq pull
  let params := (start.minus idx).fork (stop.minus idx)
  (((go arg.L.L).fork (go arg.L.R)).fork (params.fork arg.R.R.R.R)).seq .again

def interior : Code :=
  (arg.L.fork ((afterFirst.fork last).fork arg.R.R)).seq byRank

def thenCheck (u v : Code) := Code.test u.tag u v

def crosses := thenCheck (descend first low afterFirst)
  (thenCheck interior (descend last last high))

def partialCheck : Code := .test (first.less last) crosses (descend first low high)

def allCompareBody : Code :=
  .test (low.less high) (.test continueTest partialCheck byRank) (lit 0)

def allCompare : Code := Code.fn allCompareBody

variable {b : Budget} {h u d a c i j t : Nat} {U T z : V} {f g : Curve} {p q x y : Code}

abbrev Wires (b : Budget) (w : V) (p : Code) (i : Nat) :=
  Wire b allCompareBody p w (.num i)

theorem lowHigh (b : Budget) (h u : Nat) (U T : V) (f g : Curve) (a c : Nat) :
    let w := tableArgs h (layer h u U T) f g a c
    Wires b w low a ∧ Wires b w high c ∧ Wires b w extent (width h) ∧ Wires b w unit (step h u) := by
  have z := Work.same b allCompareBody (tableArgs h (layer h u U T) f g a c)
  exact ⟨z.R.L.L,z.R.L.R,z.R.R.L.L,z.R.R.L.R⟩

theorem continue_iff (one : 1 ≤ b.cap) (le : c ≤ width h) (U T : V) (f g : Curve) (a u : Nat) :
    Tests b allCompareBody continueTest (tableArgs h (layer h u U T) f g a c)
      (u < h ∧ ¬(a = 0 ∧ c = width h)) 0 := by
  obtain ⟨lo,hi,w,m⟩ := lowHigh b h u U T f g a c
  by_cases more : u < h
  · have pos : 1 < step h u := width_mono (by omega : 1 ≤ h-u)
    by_cases e : a = 0
    · subst a
      obtain ⟨i,s,r⟩ := hi.testLT w
      exact ⟨i,by omega,(Work.lit one).lt m pos (lo.iszero r)⟩
    · exact ⟨1,by omega,(Work.lit one).lt m pos (lo.nz e (Work.lit one))⟩
  · have hi : step h u ≤ 1 := by rw [step,show h-u=0 by omega,width_zero]; exact Nat.le_refl _
    exact ⟨0,by omega,(Work.lit one).ge m hi Work.zero⟩

theorem downRun (fc : QuickChild b h u f) (gc : QuickChild b h u g)
    (ptr : Wires b (tableArgs h (layer h u U T) f g a c) p i)
    (lo : Wires b (tableArgs h (layer h u U T) f g a c) x j)
    (hi : Wires b (tableArgs h (layer h u U T) f g a c) y t)
    (grid : aligned (step h u) i) (top : i+step h u ≤ width h)
    (ij : i ≤ j) (it : i ≤ t)
    (body : ∃ z, CompareJumps (shifted f i) (shifted g i) (j-i) (t-i) z ∧
      Work b q allCompare (tableArgs (h-u) T (shifted f i) (shifted g i) (j-i) (t-i)) z
        (compareCost d (h-u) u (j-i) (t-i))) :
    ∃ z, CompareJumps f g j t z ∧ Work b allCompareBody (descend p x y)
      (tableArgs h (layer h u U T) f g a c) z (compareCost d (h-u) u (j-i) (t-i)) := by
  obtain ⟨z,eq,run⟩ := body
  have e := Work.same b allCompareBody (tableArgs h (layer h u U T) f g a c)
  have args := e.R.R.L.fork ptr
  have r := (e.L.L.fork args).use (fc _ grid top allCompareBody)
  have s := (e.L.R.fork args).use (gc _ grid top allCompareBody)
  have order := ((lo.minus ptr).fork (hi.minus ptr)).fork e.R.R.R.R
  exact ⟨z,shift_cmp ij it eq,((r.fork s).fork order).use run.again⟩

theorem enterOne {P Q : Nat} (pos : 1 ≤ ends (width h) a c)
    (le : ends (step h u) P Q ≤ ends (width h) a c)
    (l : 0 < u) (r : u < h) :
    compareCost d (h-u) u P Q + 1 ≤ compareCost d h u a c := by
  have z := travel_one (d := levelCount (h-u) u) pos le
  rw [count_fewer l r] at z
  have v := Nat.mul_le_mul_left (d+2) z
  rw [Nat.mul_succ] at v
  unfold compareCost step at *
  omega

theorem enterTwo {P Q : Nat} (pos : 1 ≤ ends (width h) a c)
    (le : ends (step h u) P (step h u) + ends (step h u) 0 Q ≤ ends (width h) a c)
    (l : 0 < u) (r : u < h) :
    compareCost d (h-u) u P (step h u) +
      (d+1 + compareCost d (h-u) u 0 Q) + 1 ≤ compareCost d h u a c := by
  have z := travel_two (d := levelCount (h-u) u) pos le
  rw [count_fewer l r] at z
  have v := Nat.mul_le_mul_left (d+2) z
  rw [Nat.mul_add,Nat.mul_add] at v
  unfold compareCost step at *
  omega

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

variable {b : Budget} {h u d a c i j t : Nat} {U T z : V} {f g : Curve} {p : Code}

def Comparing (b : Budget) (u d h : Nat) (T : V) (f g : Curve) (a c : Nat) (p : Code) :=
  ∃ z, CompareJumps f g a c z ∧ Work b p allCompare (tableArgs h T f g a c) z (compareCost d h u a c)

theorem small_time (u h a c d : Nat) : d+2 ≤ compareCost d h u a c :=
  Nat.le_mul_of_pos_right _ (by unfold travel; omega)

theorem finishDirect (one : 1 ≤ b.cap) (data : Direct b u d h U f g)
    (small : ¬(u < h ∧ ¬(a = 0 ∧ c = width h))) (lo : a ≤ c) (hi : c ≤ width h) (p : Code) (T : V) :
    Comparing b u d h (layer h u U T) f g a c p := by
  obtain ⟨l,r,_,_⟩ := lowHigh b h u U T f g a c
  have lower := small_time u h a c d
  rcases Nat.lt_or_eq_of_le lo with lt|rfl
  · have grid : aligned (step h u) a ∧ aligned (step h u) c := by
      by_cases top : u < h
      · rw [show a=0 by omega,show c=width h by omega]
        exact ⟨zero_aligned _,end_aligned ..⟩
      have eq : step h u = 1 := by rw [step,show h-u=0 by omega,width_zero]
      exact ⟨aligned.all _ eq,aligned.all _ eq⟩
    obtain ⟨z,e,rk⟩ := data _ _ lo hi grid.1 grid.2 allCompareBody T
    have chk := continue_iff one hi U T f g a u
    exact ⟨z,e,(Work.enter (l.lt r lt (chk.offWire small rk))).weaken (by omega)⟩
  · exact ⟨_,.flat (fun i p q => by rw [show i=a by omega]; omega),
      (Work.enter (l.ge r (Nat.le_refl _) Work.zero)).weaken (by omega)⟩

theorem partRun (pos : 0 < u) (more : u < h) (one : 1 ≤ b.cap) (cap : width h ≤ b.cap)
    (data : Direct b u d h U f g) (fc : QuickChild b h u f) (gc : QuickChild b h u g)
    (recurse : ∀ i, aligned (step h u) i → i+step h u ≤ width h → ∀ l r,
      l ≤ r → r ≤ step h u → Comparing b u d (h-u) T (shifted f i) (shifted g i) l r p)
    (lo : a < c) (hi : c ≤ width h) (proper : ¬ (a = 0 ∧ c = width h)) :
    Comparing b u d h (layer h u U T) f g a c p := by
  let D := step h u
  let P := baseAt D a
  let Q := baseAt D (c-1)
  let X := tableArgs h (layer h u U T) f g a c
  have z := Work.same b allCompareBody X
  have small := step_pos h u
  obtain ⟨g₁,a₁,a₂⟩ := at_bounds small a
  obtain ⟨g₂,c₁,c₂⟩ := at_bounds small (c-1)
  have ptop : P + D ≤ width h := g₁.next (end_aligned ..) (by omega)
  have qtop : Q + D ≤ width h := g₂.next (end_aligned ..) (by omega)
  have pq : P ≤ Q := at_together small lo
  obtain ⟨l,r,w,m⟩ := lowHigh b h u U T f g a c
  have chk := continue_iff one hi U T f g a u
  have ne := ends_pos proper
  have pre : Wires b X first P := (l.quot m).times m (by change P ≤ _; omega)
  have nxt : Wires b X last Q := ((r.minus (Work.lit one)).quot m).times m (by change Q ≤ _; omega)
  have h₁ : P ≤ a := a₁
  have h₂ : a < P+D := a₂
  have h₃ : Q < c := by change Q ≤ c-1 at c₁; omega
  have h₄ : c ≤ Q+D := by change c-1 < Q+D at c₂; omega
  rcases Nat.lt_or_eq_of_le pq with lt|eq
  · have order : P+D ≤ Q := g₁.next g₂ lt
    have gap : Wires b X afterFirst (P+D) := pre.plus m (by omega)
    obtain ⟨z₁,e₁,w₁⟩ := downRun fc gc pre l gap g₁ ptop a₁ (by omega)
      (recurse P g₁ ptop _ _ (by omega) (by omega))
    obtain ⟨z₂,e₂,w₂⟩ := data (P+D) Q order (by omega) g₁.add g₂ allCompareBody T
    have mid : Work b allCompareBody interior X z₂ (d+1) :=
      (z.L.fork ((gap.fork nxt).fork z.R.R)).use w₂
    have res := downRun fc gc nxt nxt r g₂ qtop (Nat.le_refl _) (by omega)
      (recurse Q g₂ qtop _ _ (by omega) (by omega))
    have tail := CompareAppend e₂ mid order (Nat.le_of_lt h₃) res
    obtain ⟨k,e,run⟩ := CompareAppend e₁ w₁ (Nat.le_of_lt h₂) (by omega) tail
    have done := Work.enter (f := p) (g := allCompareBody)
      (l.lt r lo (chk.onWire ⟨more,proper⟩ (pre.lt nxt lt run)))
    refine ⟨k,e,done.weaken ?_⟩
    rw [Nat.add_sub_cancel_left,Nat.sub_self]
    exact enterTwo ne (two_ends h₁ h₃ h₄ qtop small) pos more
  · obtain ⟨k,e,run⟩ := downRun fc gc pre l r g₁ ptop a₁ (by omega)
      (recurse P g₁ ptop _ _ (by omega) (by omega))
    have fee := enterOne (d := d) ne (one_end h₁ (show c ≤ P+D by omega) ptop) pos more
    exact ⟨k,e,Work.weaken (Work.enter (l.lt r lo
      (chk.onWire ⟨more,proper⟩ (pre.ge nxt (by omega) run)))) fee⟩

theorem Across.compare (data : Across b u d h T f g) (pos : 0 < u) (one : 1 ≤ b.cap)
    (cap : width h ≤ b.cap) (lo : a ≤ c) (hi : c ≤ width h) (p : Code) :
    Comparing b u d h T f g a c p := by
  induction data generalizing a c with
  | last small order => exact finishDirect one order (by omega) lo hi p _
  | @more h U T f g more ord fc gc _ ih =>
    by_cases exactRange : a = 0 ∧ c = width h
    · exact finishDirect one ord (by omega) lo hi p _
    rcases Nat.lt_or_eq_of_le lo with lt|rfl
    · have small := Nat.le_trans (width_mono (Nat.sub_le h u)) cap
      exact partRun pos more one cap ord fc gc
        (fun _ x y _ _ l r => ih _ x y small l r) lt hi exactRange
    · obtain ⟨l,r,_,_⟩ := lowHigh b h u U T f g a a
      exact ⟨_,.flat (fun i p q => by rw [show i=a by omega]; omega),
        (Work.enter (l.ge r (Nat.le_refl _) Work.zero)).weaken
          (by have := small_time u h a a d; omega)⟩

end RangeLIS.Fast
