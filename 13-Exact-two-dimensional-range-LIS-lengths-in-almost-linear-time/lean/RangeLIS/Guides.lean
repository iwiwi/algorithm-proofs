module

public import RangeLIS.Activity

@[expose] public section

/-!
Using the last winner of a block to guide a search with one alternative.
-/

/-!
A suffix comparison of two normalized jump sequences. A zero means
equality. A pair records the direction at the first different jump.
Equal handles let the search bypass an entire interval.
-/

namespace RangeLIS

def Alike (f g : Curve) (a c : Nat) :=
  ∀ i, a ≤ i → i ≤ c → f i + g a = g i + f a

def flagV (i : Nat) := V.pair (.num i) (.num 0)

inductive CompareJumps (f g : Curve) (a c : Nat) : V → Prop
  | flat (eq : Alike f g a c) : CompareJumps f g a c (.num 0)
  | diff {j v : Nat} (lo : a ≤ j) (hi : j < c) (eq : Alike f g a j)
      (ne : f (j+1) + g a ≠ g (j+1) + f a)
      (sign : v ≠ 0 ↔ f (j+1) + g a < g (j+1) + f a) :
      CompareJumps f g a c (flagV v)

variable {f g : Curve} {a c d s j k r h v : Nat} {z : V}

theorem Alike.join (e : Alike f g a c) (i : a ≤ c) (t : Alike f g c r) : Alike f g a r := by
  intro b ab br
  rcases Nat.le_total b c with le|le
  · exact e b ab le
  have := e c i (Nat.le_refl _)
  have := t b le br
  omega

theorem Alike.restrict (e : Alike f g a c) (i : a ≤ j) (k : j ≤ c) : Alike f g j c := by
  intro b jb bc
  have := e j i k
  have := e b (by omega) bc
  omega

theorem Alike.tab (e : Alike f g s (s+width h)) (hf : Up f) (hg : Up g) :
    RangeLIS.tab h s f = RangeLIS.tab h s g := by
  apply tab_jumps hf hg
  intro i hi
  have := e (s+i) (by omega) (by omega)
  have := e (s+i+1) (by omega) (by omega)
  unfold jump
  omega

theorem alike_of_tab (hf : Up f) (hg : Up g) (e : tab h s f = tab h s g) :
    Alike f g s (s+width h) := by
  induction h generalizing s with
  | zero =>
    have eq := congrArg V.left e
    simp only [tab_mass,V.num.injEq] at eq
    have := mass_add 0 s hf
    have := mass_add 0 s hg
    intro i si is
    rw [width_zero] at *
    rcases Nat.eq_or_lt_of_le si with a|a
    · rw [a]; omega
    · rw [show i = s+1 by omega]; omega
  | succ h ih =>
    rw [width_next,←Nat.add_assoc]
    apply Alike.join (ih (congrArg (fun v => v.right.left) e)) (by omega)
    exact ih (congrArg (fun v => v.right.right) e)

theorem CompareJumps.extend (h : CompareJumps f g a c (flagV v)) (cr : c ≤ r) :
    CompareJumps f g a r (flagV v) := by
  cases h with
  | diff lo hi eq ne sign => exact .diff lo (by omega) eq ne sign

theorem CompareJumps.prepend (h : CompareJumps f g c r z) (ac : a ≤ c)
    (start : Alike f g a c) : CompareJumps f g a r z := by
  have last := start c ac (Nat.le_refl _)
  cases h with
  | flat e => exact .flat (start.join ac e)
  | diff lo hi eq ne sign =>
    exact .diff (Nat.le_trans ac lo) hi (start.join ac eq) (by omega) (by omega)

/-- An extra two units per level for the clipped initial path, and
two for the path to a detected mismatch. All skipped subtrees take
one invocation each. -/
def scanBill (h k : Nat) (z : V) :=
  1 + (if k = 0 then 0 else 2*h) + (match z with
    | .num _ => 0
    | .pair _ _ => 2*h)

theorem scan_pos (h k : Nat) (z : V) : 1 ≤ scanBill h k z := by
  unfold scanBill
  omega

theorem scan_upper (h k : Nat) (z : V) : scanBill h k z ≤ 4*h+1 := by
  cases z <;> simp only [scanBill] <;> split <;> omega

theorem scan_right (h : Nat) (z : V) (ge : width h ≤ k) :
    scanBill h (k-width h) z + 1 ≤ scanBill (h+1) k z := by
  have := width_pos h
  cases z <;> simp only [scanBill,ite_eq_right (by omega : ¬ k = 0)] <;> split <;> omega

theorem scan_left (h k v : Nat) :
    scanBill h k (flagV v) + 1 ≤ scanBill (h+1) k (flagV v) := by
  simp only [scanBill,flagV]
  split <;> omega

theorem scan_both (h k : Nat) (z : V) (nz : k = 0 → z = .num 0 → False)
    (shape : z = .num 0 ∨ ∃ v, z = flagV v) :
    scanBill h k (.num 0) + scanBill h 0 z + 1 ≤ scanBill (h+1) k z := by
  rcases shape with rfl | ⟨v,rfl⟩
  · have := fun eq => nz eq rfl
    simp only [scanBill,ite_eq_right this,ite_true]
    omega
  · simp only [scanBill,flagV,ite_true]
    split <;> omega

end RangeLIS

namespace RangeLIS
open Code

def scanArgs (h s k : Nat) (f g : Curve) :=
  V.pair (.pair (tab h s f) (tab h s g)) (.pair (.num k) (.num (width h)))

def scanRight (a : Code) :=
  let m := a.R.R.quot (lit 2)
  ((a.L.L.R.R.fork a.L.R.R.R).fork ((a.R.L.minus m).fork m)).seq .again

def jumpScanBody : Code :=
  let v := arg.L.L
  let z := arg.L.R
  let k := arg.R.L
  let m := arg.R.R.quot (lit 2)
  let first := ((v.R.L.fork z.R.L).fork (k.fork m)).seq .again
  let tail := first.keep (.test arg.L.tag arg.L (scanRight arg.R))
  let step := Code.test (k.less m) tail (scanRight arg)
  let last := (v.L.less z.L).fork (lit 0)
  .test (v.equal z) (lit 0)
    (.test (k.less arg.R.R) (.test v.R.tag step last) (lit 0))

def jumpScanCode := Code.fn jumpScanBody

variable {f g : Curve} {h k s t : Nat} {b : Budget} {p : Code} {x z : V}

theorem scan_tail (a : Wire b jumpScanBody p x (scanArgs (h+1) s k f g))
    (hp : 2 ≤ b.cap) (run : Work b jumpScanBody jumpScanCode
      (scanArgs h (s+width h) (k-width h) f g) z t) :
    Work b jumpScanBody (scanRight p) x z t := by
  have m := (a.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
  exact ((a.L.L.R.R.fork a.L.R.R.R).fork ((a.R.L.minus m).fork m)).use run.again

theorem jump_scan_work (hp : 2 ≤ b.cap) (hf : Up f) (hg : Up g)
    (hk : k ≤ width h) (s : Nat) (p : Code) :
    ∃ z, CompareJumps f g (s+k) (s+width h) z ∧
      Work b p jumpScanCode (scanArgs h s k f g) z (scanBill h k z) := by
  induction h generalizing s k p with
  | zero =>
    have e := Work.same b jumpScanBody (scanArgs 0 s k f g)
    by_cases eq : tab 0 s f = tab 0 s g
    · have a := (alike_of_tab hf hg eq).restrict (by omega : s ≤ s+k) (by omega)
      exact ⟨_,.flat a,Work.weaken (Work.enter (e.L.L.equal e.L.R eq Work.zero)) (scan_pos ..)⟩
    by_cases small : k < width 0
    · have z : k = 0 := by rw [width_zero] at small; omega
      obtain ⟨i,sgn,w⟩ := e.L.L.L.testLT e.L.R.L
      refine ⟨flagV i,.diff (j := s) (by omega) (by rw [width_zero]; omega) ?_ ?_ ?_,
        Work.weaken (Work.enter (e.L.L.different e.L.R eq (e.R.L.lt e.R.R small
          (e.L.L.R.atom (w.fork Work.zero))))) (scan_pos ..)⟩
      · intro j lo hi
        rw [z, Nat.add_zero, show j = s by omega]; omega
      · intro bad
        apply eq
        apply Alike.tab _ hf hg
        intro j lo hi
        rw [width_zero] at hi
        rw [z,Nat.add_zero] at bad
        rcases Nat.eq_or_lt_of_le lo with l|l
        · rw [l]; omega
        · rwa [show j = s+1 by omega]
      · change i ≠ 0 ↔ mass 0 s f < mass 0 s g at sgn
        have := mass_add 0 s hf
        have := mass_add 0 s hg
        simp only [z,Nat.add_zero]
        rw [width_zero] at *
        omega
    · refine ⟨.num 0,.flat ?_,Work.weaken (Work.enter (e.L.L.different e.L.R eq
        (e.R.L.ge e.R.R (by omega) Work.zero))) (scan_pos ..)⟩
      intro j lo hi
      rw [show j = s+k by omega]; omega
  | succ h ih =>
    let argV := scanArgs (h+1) s k f g
    have e := Work.same b jumpScanBody argV
    by_cases eq : tab (h+1) s f = tab (h+1) s g
    · have a := (alike_of_tab hf hg eq).restrict (by omega : s ≤ s+k) (by omega)
      exact ⟨_,.flat a,Work.weaken (Work.enter (e.L.L.equal e.L.R eq Work.zero)) (scan_pos ..)⟩
    by_cases small : k < width (h+1)
    · have half := (e.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
      have wh := width_next h
      by_cases first : k < width h
      · obtain ⟨u,lw,run⟩ := ih (Nat.le_of_lt first) s jumpScanBody
        have left := ((e.L.L.R.L.fork e.L.R.R.L).fork (e.R.L.fork half)).use run.again
        have a := Work.same b jumpScanBody (.pair u argV)
        cases lw with
        | @diff j v lo hi same ne sign =>
          refine ⟨_,CompareJumps.extend (.diff lo hi same ne sign) (by omega),?_⟩
          have rt := left.keep (a.L.node (r := scanRight arg.R) a.L)
          exact Work.weaken (Work.enter (e.L.L.different e.L.R eq (e.R.L.lt e.R.R small
            (e.L.L.R.node (e.R.L.lt half first rt))))) (scan_left ..)
        | flat same =>
          obtain ⟨z,rw,step⟩ := ih (by omega : k-width h ≤ width h) (s+width h) jumpScanBody
          rw [show s+width h+(k-width h) = s+width h by omega,
            show s+width h+width h = s+width (h+1) by omega] at rw
          have all := rw.prepend (by omega) same
          have nz : k = 0 → z = .num 0 → False := by
            rintro rfl rfl
            cases all with
            | flat norm => exact eq (norm.tab hf hg)
          have shape : z = .num 0 ∨ ∃ v, z = flagV v := by
            cases rw with
            | flat => exact .inl rfl
            | diff => exact .inr ⟨_,rfl⟩
          have right := scan_tail a.R hp step
          have rt := left.keep (a.L.atom (q := arg.L) right)
          refine ⟨z,all,Work.weaken (Work.enter (e.L.L.different e.L.R eq
            (e.R.L.lt e.R.R small (e.L.L.R.node (e.R.L.lt half first rt))))) ?_⟩
          rw [show k-width h = 0 by omega]
          exact scan_both _ _ _ nz shape
      · obtain ⟨z,rw,step⟩ := ih (by omega : k-width h ≤ width h) (s+width h) jumpScanBody
        rw [show s+width h+(k-width h) = s+k by omega,
          show s+width h+width h = s+width (h+1) by omega] at rw
        have right := scan_tail e hp step
        exact ⟨z,rw,Work.weaken (Work.enter (e.L.L.different e.L.R eq (e.R.L.lt e.R.R small
          (e.L.L.R.node (e.R.L.ge half (by omega) right))))) (scan_right _ _ (by omega))⟩
    · refine ⟨.num 0,.flat ?_,Work.weaken (Work.enter (e.L.L.different e.L.R eq
        (e.R.L.ge e.R.R (by omega) Work.zero))) (scan_pos ..)⟩
      intro j lo hi
      rw [show j = s+k by omega]; omega

end RangeLIS

/-!
Compare two right profiles in reflected coordinates. The older profile
in the table was computed at a row at least as large as the current
one. Their difference has interval sublevel sets. Its first unequal
jump from the reflected witness towards larger coordinates decides
on which side the current winner must lie, with overlap at the witness.
-/

namespace RangeLIS
open Code

variable {f g F : Curve} {a c s v i j l r t u H x y X Y : Nat} {z D : V} {b : Budget}

/-- A nonzero direction means the recorded minus current profile first
decreases. A lower value anywhere on the other side is then impossible. -/
theorem CompareJumps.leftward (h : CompareJumps f g a c z)
    (val : Valley s f g) (pos : z.left.read ≠ 0) (si : s ≤ i) (ia : i ≤ a) :
    f a + g i ≤ g a + f i := by
  cases h with
  | flat => exact False.elim (pos rfl)
  | @diff j v lo hi eq ne sign =>
    have low := sign.mp pos
    by_cases bad : f i + g a < g i + f a
    · have := val (g a+1) (f a) i a (j+1) si ia (by omega) (by omega) (by omega)
      omega
    omega

/-- The opposite direction includes a completely equal suffix. -/
theorem CompareJumps.rightward (h : CompareJumps f g a c z)
    (val : Valley s f g) (zero : z.left.read = 0) (sa : s ≤ a) (ai : a ≤ i) (ic : i ≤ c) :
    f a + g i ≤ g a + f i := by
  cases h with
  | flat e => have := e i ai ic; omega
  | @diff j v lo hi eq ne sign =>
    have no := mt sign.mpr (show ¬ v ≠ 0 from fun nz => nz zero)
    by_cases small : i ≤ j
    · have := eq i ai small; omega
    by_cases bad : f i + g a < g i + f a
    · have := val (g a) (f a) a (j+1) i sa (by omega) (by omega) (by omega) (by omega)
      omega
    omega

def Aims (d t u : Nat) := (d ≠ 0 → u ≤ t) ∧ (d = 0 → t ≤ u)

theorem CompareJumps.aim {N : Nat} (h : CompareJumps f g (N-1-t) N z)
    (val : Valley s f g) (cap : s ≤ N-1-r) (top : r ≤ N)
    (future : Wins (priority N F f) l r t) (current : Wins (priority N F g) l r u) :
    Aims z.left.read t u := by
  have := future.mem.2
  have := current.mem.2
  constructor
  · intro nz
    apply Nat.le_of_not_lt
    intro lt
    have hi := h.leftward val nz (by omega : s ≤ N-1-u) (by omega)
    have lo := future.best _ current.mem
    have strict := current.tie _ future.mem lt
    unfold priority reward at lo strict
    omega
  · intro eq
    apply Nat.le_of_not_lt
    intro lt
    have hi := h.rightward val eq (by omega) (by omega : N-1-t ≤ N-1-u) (by omega)
    have lo := current.best _ future.mem
    have strict := future.tie _ current.mem lt
    unfold priority reward at lo strict
    omega

def beacon (H t : Nat) (f : Curve) := V.pair (.num t) (tab H 0 f)

def Displays (b : Budget) (H : Nat) (D : V) (g : Curve) :=
  D.right.right = .pair (.num (width H)) (tab H 0 g) ∧ 2 ≤ b.cap

def aimCode :=
  let n := arg.R.R.R.L
  let v := arg.R.R.R.R
  let fromT := (n.minus (lit 1)).minus arg.L.L
  (((arg.L.R.fork v).fork (fromT.fork n)).seq jumpScanCode).L

theorem aim_work (hf : Up f) (hg : Up g) (val : Valley s f g)
    (cap : s ≤ width H-1-r) (top : r ≤ width H)
    (future : Wins (priority (width H) F f) l r t)
    (current : Wins (priority (width H) F g) l r u)
    (view : Displays b H D g) (p : Code) :
    ∃ i, Aims i t u ∧ Work b p aimCode (.pair (beacon H t f) D) (.num i) (duelCost H) := by
  obtain ⟨z,h,w⟩ := jump_scan_work view.2 hf hg (by omega : width H-1-t ≤ width H) 0 p
  rw [Nat.zero_add,Nat.zero_add] at h
  have dir := h.aim val cap top future current
  have e := Work.same b p (.pair (beacon H t f) D)
  have data := e.R.R.R.out view.1
  have one := Work.lit (by have := view.2; omega : 1 ≤ b.cap) (f := p) (x := V.pair (beacon H t f) D)
  have argm := (e.L.R.fork data.R).fork (((data.L.minus one).minus e.L.L).fork data.L)
  have shape : z.left = .num z.left.read := by cases h <;> rfl
  exact ⟨_,dir,((argm.use w).L.out shape).weaken
    (Nat.le_trans (scan_upper ..) (by unfold duelCost; omega))⟩

abbrev RightField := Nat → Nat → Curve

def Oriented (P : FieldOfScores) (G : RightField) (H l r : Nat) :=
  ∀ (b : Budget) (x X y Y : Nat) (D : V), x ≤ X → Displays b H D (G x y) →
    ∀ p, ∃ i, Aims i (leader P l r X Y) (leader P l r x y) ∧
      Work b p aimCode (.pair (beacon H (leader P l r X Y) (G X Y)) D)
        (.num i) (duelCost H)

end RangeLIS

/-!
A guide covers one group of levels. At a terminal it stores the
solver for that subinterval and a witness from its last active row.
Navigation returns two terminal solvers. Only then does the lookup
recurse through the next group.
-/

namespace RangeLIS
open Code

def board (i j : Nat) (u v : V) := V.pair (.pair (.num i) (.num j)) (.pair u v)

def litUp (t x : Code) :=
  Code.test (x.less t.L.L) (.lit 0) (x.less t.L.R)

def edgeBody : Code :=
  let c := arg.L.R.L
  let next := Code.test (litUp c.R arg.R) c.R c.L
  .test c.tag ((next.fork arg.R).seq .again) arg.L.R.R

def edgeCode := Code.fn edgeBody

def walkArgs (T W : V) (x : Nat) (D : V) :=
  V.pair (.pair T W) (.pair (.num x) D)

def walkPivot : Code :=
  let data := arg.R
  let c := data.L.L.R.L
  let side := (arg.L.L.fork data.R.R).seq aimCode
  .test side ((c.L.fork data.L.R).fork data.R) ((c.R.fork arg.L.R).fork data.R)

def walkBody : Code :=
  let c := arg.L.L.R.L
  let pivot := (c.L.fork arg.R.L).seq edgeCode
  let plain := (c.R.fork arg.L.R).fork arg.R
  let next := Code.test (litUp c.L arg.R.L) (pivot.keep walkPivot) plain
  .test c.tag (next.seq .again) (arg.L.R.fork arg.L.L.R.R.R)

def walkCode := Code.fn walkBody

def consultArgs (T : V) (x : Nat) (D : V) :=
  V.pair T (.pair (.num x) D)

def compareSites : Code :=
  .test ((arg.R.R.R.R.fork arg.L).seq duelCode) arg.L.R arg.L.L

def consultPair : Code :=
  let a := (arg.L.L.fork arg.R.R).seq .again
  let c := (arg.L.R.fork arg.R.R).seq .again
  (a.fork c).keep compareSites

def consultBody : Code :=
  let walk := ((arg.L.R.fork arg.L.L).fork arg.R).seq walkCode
  .test arg.L.tag (walk.keep consultPair) arg.L

def consultCode := Code.fn consultBody

def Solves (P : FieldOfScores) (G : RightField) (H t l r : Nat) (T : V) : Prop :=
  ∀ (b : Budget) x y D, x < width H → y ≤ width H →
    Judges b D (P x y) l r (duelCost H) → Displays b H D (G x y) →
    ∀ p, Work b p consultCode (consultArgs T x D) (.num (leader P l r x y)) t

def Witness (P : FieldOfScores) (G : RightField) (l r H a c : Nat) (W : V) :=
  ∀ x, x < width H → ActiveAt P l r (width H) a c x →
    ∃ X Y, x ≤ X ∧ InBand a c (leader P l r X Y) ∧
      W = beacon H (leader P l r X Y) (G X Y)

inductive Guide (P : FieldOfScores) (G : RightField) (l r H t : Nat) :
    Nat → Nat → Nat → V → Prop
  | tip {a c i j k T W} : a < c → Epoch P l r (width H) a c i j →
      Witness P G l r H a c W → Solves P G H t a c T →
      Guide P G l r H t k a c (board i j (.num 0) (.pair W T))
  | fork {a m c i j k L R} : a < m → m < c → Epoch P l r (width H) a c i j →
      Guide P G l r H t k a m L → Guide P G l r H t k m c R →
      Guide P G l r H t (k+1) a c (board i j (.pair L R) (.num 0))

variable {P : FieldOfScores} {G : RightField} {l r H t a c x k u : Nat}
  {T D z : V} {b : Budget} {p q f : Code}

theorem Solves.raise (h : Solves P G H t a c T) (le : t ≤ u) :
    Solves P G H u a c T :=
  fun b x y D hx hy J V p => (h b x y D hx hy J V p).weaken le

theorem Solves.first (a c : Nat) (ac : a < c) (h : ∀ x y, x < width H → y ≤ width H →
    ∀ j, InBand a c j → P x y j ≤ P x y a) (one : 1 ≤ t) :
    Solves P G H t a c (.num a) := by
  intro b x y D hx hy _ _ p
  have s := Work.same b consultBody (consultArgs (.num a) x D)
  have ok : leader P a c x y = a :=
    (victor_ok _ ac).unique (Wins.first a c ac (h x y hx hy))
  rw [ok]
  exact Work.weaken (Work.enter (s.L.atom s.L)) one

theorem Guide.lit (tree : Guide P G l r H t k a c T)
    (w : Wire b f p z T) (qv : Wire b f q z (.num x)) (hx : x < width H) :
    Tests b f (litUp p q) z (ActiveAt P l r (width H) a c x) 0 := by
  have h : ∃ i j g h, T = board i j g h ∧ Epoch P l r (width H) a c i j := by
    cases tree with
    | tip _ m _ _ | fork _ _ m _ _ => exact ⟨_,_,_,_,rfl,m⟩
  obtain ⟨i,j,g,h,rfl,ep⟩ := h
  rw [←ep _ hx]
  by_cases lo : x < i
  · refine ⟨0,by unfold InBand; omega,qv.lt w.L.L lo Work.zero⟩
  · obtain ⟨d,eq,s⟩ := qv.testLT w.L.R
    exact ⟨d,by unfold InBand; omega,qv.ge w.L.L (by omega) s⟩

theorem Tests.onWire {A : Prop} {s : Code} {v : V}
    (h : Tests b f p z A 0) (ok : A) (m : Work b f q z v t) :
    Work b f (.test p q s) z v t := by
  obtain ⟨d,e,w⟩ := h
  exact (w.yes (e.mpr ok) m).weaken (by omega)

theorem Tests.offWire {A : Prop} {s : Code} {v : V}
    (h : Tests b f p z A 0) (ok : ¬ A) (m : Work b f s z v t) :
    Work b f (.test p q s) z v t := by
  obtain ⟨d,e,w⟩ := h
  exact (w.no (show d = 0 from Classical.byContradiction fun nz => ok (e.mp nz)) m).weaken (by omega)

end RangeLIS

/-! A single path finds the rightmost live terminal under a guide node.
Its witness is valid simultaneously for every column of the current row. -/

namespace RangeLIS
open Code

variable {P : FieldOfScores} {G : RightField} {l r H t a c x k : Nat} {T : V} {b : Budget}

theorem Guide.edge (tree : Guide P G l r H t k a c T)
    (hx : x < width H) (live : ActiveAt P l r (width H) a c x) (p : Code) :
    ∃ u v U X Y, a ≤ u ∧ v ≤ c ∧ x ≤ X ∧ InBand u v (leader P l r X Y) ∧
      (∀ y, y ≤ width H → InBand a c (leader P l r x y) → leader P l r x y < v) ∧
      Solves P G H t u v U ∧ Work b p edgeCode (.pair T (.num x))
        (.pair (beacon H (leader P l r X Y) (G X Y)) U) (k+1) := by
  induction tree with
  | @tip a c i j k T W _ _ witness ready =>
    obtain ⟨X,Y,xX,hit,rfl⟩ := witness _ hx live
    refine ⟨a,c,T,X,Y,Nat.le_refl _,Nat.le_refl _,xX,hit,fun _ _ h => h.2,ready,?_⟩
    have z := Work.same b edgeBody
      (.pair (board i j (.num 0) (.pair (beacon H (leader P l r X Y) (G X Y)) T)) (.num x))
    exact Work.weaken (Work.enter (z.L.R.L.atom z.L.R.R)) (by omega)
  | @fork a m c i j k L R am mc _ lhs rhs il ir =>
    have w := Work.same b edgeBody (.pair (board i j (.pair L R) (.num 0)) (.num x))
    have q := rhs.lit w.L.R.L.R w.R hx
    by_cases busy : ActiveAt P l r (width H) m c x
    · obtain ⟨u,v,U,X,Y,mu,vc,xX,hit,ends,ready,run⟩ := ir busy
      refine ⟨u,v,U,X,Y,by omega,vc,xX,hit,?_,ready,?_⟩
      · intro y hy inRange
        by_cases my : m ≤ leader P l r x y
        · exact ends y hy ⟨my,inRange.2⟩
        have := hit.1
        have := hit.2
        omega
      · have right := q.onWire (s := arg.L.R.L.L) busy w.L.R.L.R
        exact Work.enter (w.L.R.L.node ((right.fork w.R).use run.again))
    · have remains : ActiveAt P l r (width H) a m x := by
        obtain ⟨y,hy,ok⟩ := live
        exact ⟨y,hy,ok.1,Nat.lt_of_not_ge (fun my => busy ⟨y,hy,my,ok.2⟩)⟩
      obtain ⟨u,v,U,X,Y,au,vm,xX,hit,ends,ready,run⟩ := il remains
      refine ⟨u,v,U,X,Y,au,by omega,xX,hit,?_,ready,?_⟩
      · intro y hy inRange
        exact ends y hy ⟨inRange.1,Nat.lt_of_not_ge (fun my => busy ⟨y,hy,my,inRange.2⟩)⟩
      · have left := q.offWire (q := arg.L.R.L.R) busy w.L.R.L.L
        exact Work.enter (w.L.R.L.node ((left.fork w.R).use run.again))

end RangeLIS

/-!
At each step in a guide, the global winner is either in the search
interval or is the result of the one pending solver to its left.
We reason about this result without evaluating the solver on the way
down. We run both solvers only at the end of the search.
-/

namespace RangeLIS
open Code

def walkSteps (H k : Nat) := (k+1)*(k+2+duelCost H)

def routeCost (H t k : Nat) := walkSteps H k + (t+t+duelCost H) + 1

theorem walk_succ (H k : Nat) :
    k+1+duelCost H+walkSteps H k+1 ≤ walkSteps H (k+1) := by
  unfold walkSteps
  rw [Nat.succ_mul (k+1)]
  have := Nat.mul_le_mul_left (k+1) (by omega : k+2+duelCost H ≤ k+1+2+duelCost H)
  omega

def CoversWinner (b : Budget) (D : V) (t l r x z : Nat) (F U : V) :=
  ∃ i j, l ≤ i ∧ i ≤ j ∧ j < r ∧ (z = i ∨ z = j) ∧
    Work b consultBody consultCode (consultArgs F x D) (.num i) t ∧
    Work b consultBody consultCode (consultArgs U x D) (.num j) t

variable {P : FieldOfScores} {G : RightField} {l r H t a m c x y k : Nat}
  {T F D : V} {b : Budget}

theorem Guide.walk (tree : Guide P G l r H t k a c T)
    (h : Contest P l r) (A : Oriented P G H l r)
    (hx : x < width H) (hy : y ≤ width H)
    (J : Judges b D (P x y) l r (duelCost H)) (view : Displays b H D (G x y))
    (lo : l ≤ a) (hi : c ≤ r) {i : Nat} (li : l ≤ i) (ia : i ≤ a)
    (alt : leader P l r x y = i ∨ InBand a c (leader P l r x y))
    (pending : Work b consultBody consultCode (consultArgs F x D) (.num i) t) :
    ∃ U V, CoversWinner b D t l r x (leader P l r x y) U V ∧
      Work b consultBody walkCode (walkArgs T F x D) (.pair U V) (walkSteps H k) := by
  induction tree generalizing i F with
  | @tip a c u v k T W ac _ _ ready =>
    let j := leader P a c x y
    have sl : Wins (P x y) a c j := victor_ok _ ac
    have sw := (ready b x y D hx hy (J.restrict lo hi) view consultBody)
    refine ⟨F,T,⟨i,j,li,Nat.le_trans ia sl.mem.1,Nat.lt_of_lt_of_le sl.mem.2 hi,
      alt.imp_right (fun here => ((h.wins x y).shrink lo hi here).unique sl),pending,sw⟩,?_⟩
    have w := Work.same b walkBody (walkArgs (board u v (.num 0) (.pair W T)) F x D)
    exact Work.weaken (Work.enter (w.L.L.R.L.atom (w.L.R.fork w.L.L.R.R.R)))
      (by unfold walkSteps; exact Nat.mul_pos (Nat.succ_pos _) (by omega))
  | @fork a m c u v k L R am mc _ lhs rhs il ir =>
    let z := walkArgs (board u v (.pair L R) (.num 0)) F x D
    have w := Work.same b walkBody z
    let kids := arg.L.L.R.L
    have lit := lhs.lit w.L.L.R.L.L w.R.L hx
    have step := walk_succ H k
    by_cases live : ActiveAt P l r (width H) a m x
    · obtain ⟨s,q,U,X,Y,as',qm,xX,hit,ends,ready,er⟩ :=
        lhs.edge (b := b) hx live walkBody
      have pivot := (w.L.L.R.L.L.fork w.R.L).use er
      let data := V.pair (beacon H (leader P l r X Y) (G X Y)) U
      have d := Work.same b walkBody (.pair data z)
      obtain ⟨o,dir,aim⟩ := A _ x X y Y D xX view walkBody
      have cmp := (d.L.L.fork d.R.R.R).use aim
      have ts := hit.1
      have tq := hit.2
      by_cases go : o ≠ 0
      · have left : leader P l r x y = i ∨ InBand a m (leader P l r x y) := by
          exact alt.imp_right (fun h => ⟨h.1,by have := dir.1 go; omega⟩)
        obtain ⟨U',V',ok,run⟩ := il lo (by omega) li ia left pending
        have turn : Work b walkBody walkPivot (.pair data z) (walkArgs L F x D) (duelCost H) :=
          cmp.yes go ((d.R.L.L.R.L.L.fork d.R.L.R).fork d.R.R)
        have next := lit.onWire (s := (kids.R.fork arg.L.R).fork arg.R) live (pivot.keep turn)
        exact ⟨U',V',ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) step⟩
      · have ge := dir.2 (by omega)
        let j := leader P s q x y
        have sl : Wins (P x y) s q j := victor_ok _ (by omega)
        have newAlt : leader P l r x y = j ∨ InBand m c (leader P l r x y) := by
          have low : a ≤ leader P l r x y := by omega
          have high : leader P l r x y < c := by
            rcases alt with eq|here
            · omega
            exact here.2
          rcases Nat.lt_or_ge (leader P l r x y) m with lt|big
          · have before := ends y hy ⟨low,lt⟩
            exact .inl (((h.wins x y).shrink (by omega) (by omega) ⟨by omega,before⟩).unique sl)
          · exact .inr ⟨big,high⟩
        have pend := ready b x y D hx hy (J.restrict (by omega) (by omega)) view consultBody
        obtain ⟨U',V',ok,run⟩ := ir (by omega) hi
          (Nat.le_trans (by omega) sl.mem.1) (Nat.le_trans (Nat.le_of_lt sl.mem.2) qm) newAlt pend
        have turn : Work b walkBody walkPivot (.pair data z) (walkArgs R U x D) (duelCost H) :=
          cmp.no (by change o = 0; omega) ((d.R.L.L.R.L.R.fork d.L.R).fork d.R.R)
        have next := lit.onWire (s := (kids.R.fork arg.L.R).fork arg.R) live (pivot.keep turn)
        exact ⟨U',V',ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) step⟩
    · have right : leader P l r x y = i ∨ InBand m c (leader P l r x y) :=
        alt.imp_right fun here => ⟨Nat.le_of_not_lt (fun lt => live ⟨y,hy,here.1,lt⟩),here.2⟩
      obtain ⟨U,V,ok,run⟩ := ir (by omega) hi li (by omega) right pending
      have next := lit.offWire (q := ((kids.L.fork arg.R.L).seq edgeCode).keep walkPivot)
        live ((w.L.L.R.L.R.fork w.L.R).fork w.R)
      exact ⟨U,V,ok,Work.weaken (Work.enter (w.L.L.R.L.node (next.seq run.again))) (by omega)⟩

end RangeLIS

/-! The last two candidates are in increasing order, so a single
score comparison with left priority implements the global tie rule. -/

namespace RangeLIS
open Code

variable {P : FieldOfScores} {G : RightField} {l r H t x y k : Nat}
  {T U W D : V} {b : Budget}

theorem CoversWinner.finish (candidates : CoversWinner b D t l r x (leader P l r x y) U W)
    (h : Contest P l r) (J : Judges b D (P x y) l r (duelCost H)) (T : V) :
    Work b consultBody consultPair (.pair (.pair U W) (consultArgs T x D))
      (.num (leader P l r x y)) (t+t+duelCost H) := by
  obtain ⟨i,j,li,ij,jr,alt,left,right⟩ := candidates
  have e := Work.same b consultBody (.pair (.pair U W) (consultArgs T x D))
  have first := (e.L.L.fork e.R.R).use left.again
  have second := (e.L.R.fork e.R.R).use right.again
  have w := Work.same b consultBody
    (.pair (.pair (.num i) (.num j)) (.pair (.pair U W) (consultArgs T x D)))
  have il : InBand l r i := ⟨li,by omega⟩
  have jl : InBand l r j := ⟨by omega,jr⟩
  obtain ⟨d,cmp,run⟩ := J i j il jl consultBody
  have test := (w.R.R.R.R.fork w.L).use run
  have win := h.wins x y
  apply (first.fork second).keep
  by_cases go : d ≠ 0
  · have eq : leader P l r x y = j := alt.resolve_left (by
      intro e
      have := win.best _ jl
      rw [e] at this
      exact Nat.not_lt_of_le this (cmp.mp go))
    exact test.yes go (w.L.R.out (congrArg V.num eq.symm))
  · have eq : leader P l r x y = i := by
      rcases alt with e|e
      · exact e
      by_cases lt : i < leader P l r x y
      · have := win.tie _ il lt
        rw [e] at this
        exact False.elim (go (cmp.mpr this))
      omega
    exact test.no (by change d = 0; omega) (w.L.L.out (congrArg V.num eq.symm))

theorem Guide.solves (tree : Guide P G l r H t k l r T)
    (h : Contest P l r) (A : Oriented P G H l r) (pos : 1 ≤ t) :
    Solves P G H (routeCost H t k) l r (.pair (.num l) T) := by
  intro b x y D hx hy J view p
  have init := Work.same b consultBody (consultArgs (.num l) x D)
  have pending : Work b consultBody consultCode (consultArgs (.num l) x D) (.num l) t :=
    Work.weaken (Work.enter (init.L.atom init.L)) pos
  obtain ⟨F,U,both,run⟩ := tree.walk h A hx hy J view (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (.inr (h.wins x y).mem) pending
  have e := Work.same b consultBody (consultArgs (.pair (.num l) T) x D)
  have path := ((e.L.R.fork e.L.L).fork e.R).use run
  exact Work.enter (e.L.node (path.keep (both.finish h J _)))

end RangeLIS
