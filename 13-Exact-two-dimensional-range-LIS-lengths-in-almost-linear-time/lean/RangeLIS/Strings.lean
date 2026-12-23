module

public import RangeLIS.Address

@[expose] public section

/-!
Reduced binary strings and their interpretation as chains of letters.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

/-- Zero denotes the empty word. A positive integer denotes one letter. -/
def letters : V → List Nat
  | .num n => if n = 0 then [] else [n]
  | .pair l r => letters l ++ letters r

/-- A nonempty string with q letters expands to exactly 2q-1 nodes. -/
def Trim : V → Prop
  | .num _ => True
  | .pair l r => Trim l ∧ Trim r ∧ l ≠ .num 0 ∧ r ≠ .num 0

def concatenate : V → V → V
  | .num 0, r => r
  | l, .num 0 => l
  | l, r => .pair l r

def concatenateCode :=
  Code.test (arg.L.equal (lit 0)) arg.R (.test (arg.R.equal (lit 0)) arg.L arg)

variable {x y z v : V} {b : Budget} {p : Code} {u h i : Nat}

theorem concatenateNode (a : x ≠ .num 0) (c : y ≠ .num 0) :
    concatenate x y = .pair x y := by
  rw [concatenate] <;> assumption

theorem rightEmpty (x : V) : concatenate x (.num 0) = x := by
  cases x with
  | num n => cases n <;> rfl
  | pair => rfl

theorem joinLetters (x y : V) : letters (concatenate x y) = letters x ++ letters y := by
  by_cases a : x = .num 0
  · subst x; simp [concatenate,letters]
  by_cases c : y = .num 0
  · subst y; simp [rightEmpty,letters]
  rw [concatenateNode a c,letters]

theorem Trim.join (a : Trim x) (c : Trim y) : Trim (concatenate x y) := by
  by_cases l : x = .num 0
  · subst x; exact c
  by_cases r : y = .num 0
  · subst y; rwa [rightEmpty]
  rw [concatenateNode l r]
  exact ⟨a,c,l,r⟩

theorem Trim.has (a : Trim x) (ne : x ≠ .num 0) : 0 < (letters x).length := by
  induction x with
  | num n => simp [letters,show n ≠ 0 from fun h => ne (congrArg V.num h)]
  | pair l r ih _ =>
    rw [letters,List.length_append]
    have := ih a.1 a.2.2.1
    omega

theorem joinRun (b : Budget) (p : Code) (x y : V) :
    Wire b p concatenateCode (.pair x y) (concatenate x y) := by
  have e := Work.same b p (.pair x y)
  by_cases a : x = .num 0
  · subst x; exact e.L.equal Work.zero rfl e.R
  apply e.L.different Work.zero a
  by_cases c : y = .num 0
  · subst y; rw [rightEmpty]; exact e.R.equal Work.zero rfl e.L
  rw [concatenateNode a c]
  exact e.R.different Work.zero c e

def prependTag (x v : V) := V.pair (concatenate x v.left) v.right

def prependTagCode := ((arg.L.fork arg.R.L).seq concatenateCode).fork arg.R.R

theorem tagRun (b : Budget) (p : Code) (x v : V) :
    Wire b p prependTagCode (.pair x v) (prependTag x v) := by
  have e := Work.same b p (.pair x v)
  exact ((e.L.fork e.R.L).use (joinRun ..)).fork e.R.R

/-- Zero-based cap. Index i records the witness for upper cap i+1.
Only the tags on that path are read. Children below height zero are ignored. -/
def tape : Nat → V → Nat → List Nat
  | 0, v, _ => letters v.left
  | h+1, v, i => letters v.left ++
      if i < width h then tape h v.right.left i else tape h v.right.right (i-width h)

theorem tapeTag (h i : Nat) (x v : V) :
    tape h (prependTag x v) i = letters x ++ tape h v i := by
  cases h <;> simp only [tape,prependTag,V.left,V.right,joinLetters,List.append_assoc]

theorem tapeLeft (m : i < width h) (v : V) :
    tape (h+1) v i = tape h (prependTag v.left v.right.left) i := by
  rw [tape,ite_eq_left m,tapeTag]

theorem tapeRight (m : width h ≤ i) (v : V) :
    tape (h+1) v i = tape h (prependTag v.left v.right.right) (i-width h) := by
  rw [tape,ite_eq_right (Nat.not_lt.mpr m),tapeTag]

theorem tapePair (x y : V) (h i : Nat) :
    tape (h+1) (.pair (.num 0) (.pair x y)) i =
      if i < width h then tape h x i else tape h y (i-width h) := by
  simp only [tape,letters,ite_true,V.left,V.right,List.nil_append]

theorem tapeBlank (h i : Nat) : tape h (.num 0) i = [] := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp [tape,letters,V.left,V.right,ih]

/-- During a cold pass Q is false. In the lookup proof we instantiate Q
with True and retain the calls reached in the actual completed dictionary. -/
def Seen (Q : Prop) (b : Budget) (f p : Code) (x : V) : Prop := Q → Cached b f p x

variable {Q : Prop} {f g k : Code} {t : Nat}

theorem Seen.before (s : Seen Q b f (.seq p g) x) : Seen Q b f p x :=
  fun q => (s q).before

theorem Seen.after (s : Seen Q b f (.seq p g) x) (w : Work b f p x y t) :
    Seen Q b f g y := fun q => (s q).after w

theorem Seen.left (s : Seen Q b f (.fork p g) x) : Seen Q b f p x :=
  fun q => (s q).fork.1

theorem Seen.right (s : Seen Q b f (.fork p g) x) : Seen Q b f g x :=
  fun q => (s q).fork.2

theorem Seen.body (s : Seen Q b f (.fn g) x) : Seen Q b g g x :=
  fun q => (s q).body

theorem Seen.next (s : Seen Q b g .again x) : Seen Q b f (.fn g) x :=
  fun q => (s q).unroll.frame _

theorem Seen.yes (s : Seen Q b f (.test p g k) x) (a : Wire b f p x (.num (i+1))) :
    Seen Q b f g x := fun q => (s q).yes a (by exact Nat.succ_ne_zero _)

theorem Seen.no (s : Seen Q b f (.test p g k) x) (a : Wire b f p x (.num 0)) :
    Seen Q b f k x := fun q => (s q).no a rfl

theorem Seen.lt {j : Nat} {d : Code} (s : Seen Q b f (.test (p.less d) g k) x)
    (a : Wire b f p x (.num i)) (c : Wire b f d x (.num j)) (h : i < j) :
    Seen Q b f g x := fun q => (s q).lt a c h

theorem Seen.ge {j : Nat} {d : Code} (s : Seen Q b f (.test (p.less d) g k) x)
    (a : Wire b f p x (.num i)) (c : Wire b f d x (.num j)) (h : j ≤ i) :
    Seen Q b f k x := fun q => (s q).ge a c h

end RangeLIS.Report

/-!
Moving down one digit of a cap tree, preserving the concatenated prefix.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

/-- A call is keyed by the children and omits the prefix of the root.
A new tag on an old body therefore needs no new table of skips. -/
def hopBody : Code :=
  let body := arg.L
  let n := arg.R.L.L
  let w := arg.R.L.R
  let j := arg.R.R
  let m := n.quot (lit 2)
  let go := fun (v x : Code) =>
    (v.L.fork ((v.R.fork ((m.fork w).fork x)).seq .again)).seq prependTagCode
  .test (w.less n) (.test (j.less m) (go body.L j) (go body.R (j.minus m)))
    ((lit 0).fork body)

def hop := Code.fn hopBody

def Tabled (Q : Prop) (b : Budget) (u h : Nat) (body : V) :=
  ∀ i, aligned (step h u) i → i+step h u ≤ width h →
    Seen Q b arg hop (jumped body h (h-u) i)

def LitTree (Q : Prop) (b : Budget) (u : Nat) : Nat → V → Prop
  | 0, v => Trim v.left
  | h+1, v => Trim v.left ∧ Tabled Q b u (h+1) v.right ∧
      LitTree Q b u h v.right.left ∧ LitTree Q b u h v.right.right

variable {Q : Prop} {b : Budget} {p : Code} {u h w i : Nat} {v x : V}

theorem LitTree.top (t : LitTree Q b u h v) : Trim v.left := by
  cases h with
  | zero => exact t
  | succ => exact t.1

theorem LitTree.retag (t : LitTree Q b u h v) (a : Trim x) :
    LitTree Q b u h (.pair x v.right) := by
  cases h with
  | zero => exact a
  | succ => exact ⟨a,t.2⟩

theorem LitTree.push (t : LitTree Q b u h v) (a : Trim x) :
    LitTree Q b u h (prependTag x v) := t.retag (a.join t.top)

theorem LitTree.left (t : LitTree Q b u (h+1) v) :
    LitTree Q b u h (prependTag v.left v.right.left) :=
  t.2.2.1.push t.top

theorem LitTree.right (t : LitTree Q b u (h+1) v) :
    LitTree Q b u h (prependTag v.left v.right.right) :=
  t.2.2.2.push t.top

theorem hopRun (hp : 2 ≤ b.cap) (t : LitTree Q b u h v) (le : w ≤ h)
    (al : aligned (width w) i) (hi : i+width w ≤ width h) (p : Code) :
    ∃ y, Work b p hop (jumped v.right h w i) y (h-w+1) ∧ LitTree Q b u w y ∧
      ∀ j, j < width w → tape h v (i+j) = letters v.left ++ tape w y j := by
  induction h using Nat.strongRecOn generalizing i v with
  | ind h ih =>
    have e := Work.same b hopBody (jumped v.right h w i)
    by_cases eq : w = h
    · subst w
      refine ⟨.pair (.num 0) v.right,?_,t.retag (x := .num 0) trivial,?_⟩
      · exact (Work.enter (e.R.L.R.ge e.R.L.L (Nat.le_refl _) (Work.zero.fork e.L))).weaken (by omega)
      intro j _
      have l : i = 0 := by omega
      subst i
      cases h <;> simp [tape,letters,V.left,V.right]
    cases h with
    | zero => omega
    | succ h =>
      have low : w ≤ h := by omega
      have alM := onSmaller (show aligned (width h) (width h) from
        ⟨1,Nat.one_mul _⟩) low
      have half := (e.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half h))
      have z := half.fork e.R.L.R
      have hw := width_next h
      by_cases l : i < width h
      · have room := al.next alM l
        obtain ⟨y,r,s,k⟩ := ih h (by omega) t.2.2.1 low al room
        have x := (e.L.L.R.fork (z.fork e.R.R)).use r.again
        have a := (e.L.L.L.fork x).seq (tagRun ..)
        refine ⟨_,?_,s.push t.2.2.1.top,?_⟩
        · apply Work.weaken (Work.enter (e.R.L.R.lt e.R.L.L (width_lt (by omega))
            (e.R.R.lt half l a))) (by omega)
        intro j hj
        rw [tape,ite_eq_left (by omega : i+j < width h),k j hj,tapeTag]
      · obtain ⟨y,r,s,k⟩ := ih h (by omega) t.2.2.2 low (alM.minus al) (by omega)
        have x := (e.L.R.R.fork (z.fork (e.R.R.minus half))).use r.again
        have a := (e.L.R.L.fork x).seq (tagRun ..)
        refine ⟨_,?_,s.push t.2.2.2.top,?_⟩
        · apply Work.weaken (Work.enter (e.R.L.R.lt e.R.L.L (width_lt (by omega))
            (e.R.R.ge half (by omega) a))) (by omega)
        intro j hj
        rw [tape,ite_eq_right (by omega : ¬i+j < width h),
          show i+j-width h = i-width h+j by omega,k j hj,tapeTag]

def batchWorker (worker : Code) :=
  let m := arg.L.R.R
  (arg.L.L.fork (arg.L.R.fork (arg.R.times m))).seq worker

def prepare (worker : Code) :=
  let m := digitStep arg.R.L arg.R.R
  ((arg.L.fork (arg.R.L.fork m)).fork (arg.R.L.quot m)).seq (eachCode (batchWorker worker))

def prepArgs (v : V) (h u : Nat) := V.pair v (.pair (.num (width h)) (.num (width u)))
def unitArgs (v : V) (h u i : Nat) := V.pair v (.pair (scale h u) (.num i))

def prepCost (u k : Nat) := width u * (k+1)+1

theorem prepareRun {worker : Code} {k : Nat} {P : Nat → Prop}
    (hp : 1 ≤ b.cap) (cap : width h ≤ b.cap)
    (task : ∀ i, aligned (step h u) i → i+step h u ≤ width h → ∀ p,
      Seen Q b p worker (unitArgs v h u i) →
      (∃ y, Work b p worker (unitArgs v h u i) y k) ∧ P i)
    (s : Seen Q b p (prepare worker) (prepArgs v h u)) :
    Work b p (prepare worker) (prepArgs v h u) (.num 0) (prepCost u k) ∧
    ∀ i, aligned (step h u) i → i+step h u ≤ width h → P i := by
  have e := Work.same b p (prepArgs v h u)
  have m := digitRun hp e.R.L e.R.R
  have div : width h / step h u = width (min h u) := by
    rw [←step_full h u,Nat.mul_div_cancel _ (step_pos h u)]
  have cfg := (e.L.fork (e.R.L.fork m)).fork ((e.R.L.quot m).out (congrArg V.num div))
  let a := V.pair v (scale h u)
  let f := eachBody (batchWorker worker)
  have both : ∀ j, j < width (min h u) →
      (∃ y, Work b f (batchWorker worker) (.pair a (.num j)) y k) ∧ P (j*step h u) := by
    intro j lt
    have top := Nat.mul_le_mul_right (step h u) lt
    rw [Nat.succ_mul,step_full] at top
    have num : j*step h u ≤ b.cap := by omega
    have w := Work.same b f (.pair a (.num j))
    have enter := w.L.L.fork (w.L.R.fork (w.R.times w.L.R.R num))
    have now : Seen Q b f (batchWorker worker) (.pair a (.num j)) :=
      fun q => cached_each hp (s.after cfg q) j lt
    obtain ⟨⟨y,r⟩,done⟩ := task _ ⟨j,rfl⟩ top f (now.after enter)
    exact ⟨⟨_,enter.use r⟩,done⟩
  constructor
  · exact cfg.use ((each_work hp (fun j lt => (both j lt).1) p).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_mono (Nat.min_le_right ..))) _))
  · rintro _ ⟨j,rfl⟩ hi
    have small : j < width (min h u) := by
      apply Nat.lt_of_not_le
      intro large
      have c := Nat.mul_le_mul_right (step h u) large
      rw [step_full] at c
      have := step_pos h u
      omega
    exact (both j small).2

theorem LitTree.dark (z : LitTree Q b u h x) : LitTree False b u h x := by
  induction h generalizing x with
  | zero => exact z.top
  | succ h ih => exact ⟨z.top,fun _ _ _ q => q.elim,ih z.2.2.1,ih z.2.2.2⟩

/-- Install a new cap node with two children. The descriptor supplies the
physical width of the whole new node and the maximum radix. -/
def link :=
  ((arg.seq (prepare hop)).seq (lit 0)).fork arg.L

def linkCost (u : Nat) := prepCost u (u+1)

theorem linkRun {y : V} (hp : 2 ≤ b.cap) (cap : width (h+1) ≤ b.cap)
    (l : LitTree Q b u h x) (r : LitTree Q b u h y)
    (s : Seen Q b p link (prepArgs (.pair x y) (h+1) u)) :
    Work b p link (prepArgs (.pair x y) (h+1) u) (.pair (.num 0) (.pair x y)) (linkCost u) ∧
    LitTree Q b u (h+1) (.pair (.num 0) (.pair x y)) := by
  have e := Work.same b p (prepArgs (.pair x y) (h+1) u)
  have unit : 1 ≤ b.cap := by omega
  let body := V.pair x y
  have old : LitTree False b u (h+1) (.pair (.num 0) body) :=
    ⟨trivial,fun _ _ _ q => q.elim,l.dark,r.dark⟩
  have run := prepareRun (k := u+1)
    (P := fun i => Seen Q b arg hop (jumped body (h+1) (h+1-u) i)) unit cap
    (fun i al hi f seen => by
      obtain ⟨v,r,_,_⟩ := hopRun hp old (Nat.sub_le (h+1) u) al hi f
      exact ⟨⟨_,r.weaken (by omega)⟩,fun q => (seen q).frame _⟩) (s.left.before.after e)
  exact ⟨((e.use run.1).seq Work.zero).fork e.L,trivial,run.2,l,r⟩

def tapeArgs (v : V) (h u i : Nat) := V.pair (prepArgs v h u) (.num i)

def readTapeBody : Code :=
  let v := arg.L.L
  let n := arg.L.R.L
  let Z := arg.L.R.R
  let m := digitStep n Z
  let off := prefixCode arg.R m
  let child := (v.R.fork ((n.fork m).fork off)).seq hop
  let rest := ((child.fork (m.fork Z)).fork (arg.R.minus off)).seq .again
  let stop := (v.L.fork child.L).seq concatenateCode
  .test ((lit 1).less n) (.test (Z.less n) ((v.L.fork rest).seq concatenateCode) stop) v.L

def readTape := Code.fn readTapeBody

theorem tapeRun (two : 2 ≤ b.cap) (cap : width h ≤ b.cap) (pos : 0 < u)
    (litTree : LitTree True b u h v) (lt : i < width h) (p : Code) :
    ∃ y, Trim y ∧ letters y = tape h v i ∧
      Work b p readTape (tapeArgs v h u i) y (levelCount h u) := by
  induction h using Nat.strongRecOn generalizing i v with
  | ind h ih =>
    have e := Work.same b readTapeBody (tapeArgs v h u i)
    have unit : 1 ≤ b.cap := by omega
    have count : 1 ≤ levelCount h u := Nat.succ_le_succ (Nat.zero_le _)
    cases h with
    | zero =>
      exact ⟨_,litTree.top,rfl,Work.weaken (Work.enter
        ((Work.lit unit).ge e.L.R.L (by exact Nat.le_refl _) e.L.L.L)) count⟩
    | succ h =>
      have low : (1 : Nat) < width (h+1) := width_lt (by omega : 0 < h+1)
      have le := Nat.sub_le (h+1) u
      have room := baseFits le lt
      obtain ⟨al,left,right⟩ := at_bounds (step_pos (h+1) u) i
      obtain ⟨y,r,s,k⟩ := hopRun two litTree le al room arg
      have z := (litTree.2.1 _ al room trivial).result r rfl
      have m := digitRun unit e.L.R.L e.L.R.R
      have off := prefixRun e.R m (Nat.le_trans (Nat.le_of_lt lt) cap)
      have go := (e.L.L.R.fork ((e.L.R.L.fork m).fork off)).use z.reframe
      let j := i-baseAt (step (h+1) u) i
      have small : j < width (h+1-u) := by unfold j; unfold step at *; omega
      have eq := k j small
      rw [show baseAt (step (h+1) u) i+j = i from Nat.add_sub_of_le left] at eq
      by_cases more : u < h+1
      · obtain ⟨v',tm,ex,rn⟩ := ih (h+1-u) (by omega) (Nat.le_trans (width_mono le) cap) s small
        have call := ((go.fork (m.fork e.L.R.R)).fork (e.R.minus off)).use rn.again
        refine ⟨_,litTree.top.join tm,by rw [joinLetters,ex,eq],?_⟩
        rw [← count_fewer pos more]
        apply Work.enter
        apply (Work.lit unit).lt e.L.R.L low
        apply e.L.R.R.lt e.L.R.L (width_lt more)
        exact ((e.L.L.L.fork call).seq (joinRun ..)).weaken (by omega)
      · have short := Nat.le_of_not_lt more
        have ez := Nat.sub_eq_zero_of_le short
        have tm := s.top
        rw [ez] at eq
        refine ⟨_,litTree.top.join tm,by rw [joinLetters,eq,tape],?_⟩
        apply Work.weaken _ count
        apply Work.enter
        apply (Work.lit unit).lt e.L.R.L low
        apply e.L.R.R.ge e.L.R.L (width_mono short)
        exact (e.L.L.L.fork go.L).use (joinRun ..)

end RangeLIS.Report

/-!
Path copying at one boundary between upper caps.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def cutArgs (x y : V) (h u i : Nat) :=
  V.pair (.pair x y) (.pair (.pair (.num (width h)) (.num (width u))) (.num i))

def pushLeft (v : Code) := (v.L.fork v.R.L).seq prependTagCode
def pushRight (v : Code) := (v.L.fork v.R.R).seq prependTagCode

def cutBoth : Code :=
  let x := arg.L.L
  let y := arg.L.R
  let n := arg.R.L.L
  let i := arg.R.R
  let m := n.quot (lit 2)
  let down := fun (a d j : Code) =>
    ((a.fork d).fork ((m.fork arg.R.L.R).fork j)).seq .again
  let l := (down (pushLeft x) (pushLeft y) i).fork (pushRight y)
  let r := (pushLeft x).fork (down (pushRight x) (pushRight y) (i.minus m))
  (.test (i.less m) l r : Code).fork arg.R.L

def cutBody : Code :=
  .test ((lit 1).less arg.R.L.L) (cutBoth.seq link) (.test arg.R.R arg.L.L arg.L.R)

def cut := Code.fn cutBody
def cutTime (u h : Nat) := h*(linkCost u+1)+1

theorem pushLeftRun {b : Budget} {p f : Code} {v x : V} (e : Wire b f p v x) :
    Wire b f (pushLeft p) v (prependTag x.left x.right.left) :=
  (e.L.fork e.R.L).use (tagRun ..)

theorem pushRightRun {b : Budget} {p f : Code} {v x : V} (e : Wire b f p v x) :
    Wire b f (pushRight p) v (prependTag x.left x.right.right) :=
  (e.L.fork e.R.R).use (tagRun ..)

variable {Q : Prop} {b : Budget} {p : Code} {u h w i : Nat} {v x y : V}

theorem cutRun (two : 2 ≤ b.cap) (cap : width h ≤ b.cap)
    (a : LitTree Q b u h x) (d : LitTree Q b u h y)
    (hot : Seen Q b p cut (cutArgs x y h u i)) :
    ∃ z, LitTree Q b u h z ∧ Work b p cut (cutArgs x y h u i) z (cutTime u h) ∧
      ∀ j, j < width h → tape h z j = if j < i then tape h x j else tape h y j := by
  have one : 1 ≤ b.cap := by omega
  induction h generalizing x y i with
  | zero =>
    have e := Work.same b cutBody (cutArgs x y 0 u i)
    have le : width 0 ≤ 1 := Nat.le_refl _
    by_cases z : i = 0
    · subst i
      refine ⟨y,d,?_,by simp⟩
      exact Work.weaken (Work.enter ((Work.lit one).ge e.R.L.L le (e.R.R.iszero e.L.R)))
        (by simp [cutTime])
    · refine ⟨x,a,?_,?_⟩
      · exact Work.weaken (Work.enter ((Work.lit one).ge e.R.L.L le (e.R.R.nz z e.L.L)))
          (by simp [cutTime])
      intro j lt; rw [width_zero] at lt; rw [ite_eq_left (by omega : j < i)]
  | succ h ih =>
    have e := Work.same b cutBody (cutArgs x y (h+1) u i)
    have hw := width_next h
    have lo : 1 < width (h+1) := width_lt (Nat.succ_pos h)
    have m := (e.R.L.L.quot (Work.lit two)).out (congrArg V.num (width_half h))
    have c := hot.body.lt (Work.lit one) e.R.L.L lo
    have sub : width h ≤ b.cap := by omega
    have l := pushLeftRun e.L.L
    have r := pushRightRun e.L.R
    by_cases lt : i < width h
    · have next := (l.fork (pushLeftRun e.L.R)).fork ((m.fork e.R.L.R).fork e.R.R)
      obtain ⟨z,t,w,eq⟩ := ih sub a.left d.left
        ((c.before.left.lt e.R.R m lt).left.after next).next
      have go := next.use w.again
      have load : Work b cutBody cutBoth _ (prepArgs (.pair z (prependTag y.left y.right.right)) (h+1) u) (cutTime u h) :=
        (e.R.R.lt m lt (go.fork r)).fork e.R.L
      obtain ⟨run,ok⟩ := linkRun two cap t d.right (c.after load)
      refine ⟨_,ok,?_,?_⟩
      · exact Work.weaken (Work.enter ((Work.lit one).lt e.R.L.L lo (load.seq run)))
          (by unfold cutTime; rw [Nat.succ_mul]; omega)
      intro j _
      rw [tapePair]
      by_cases left : j < width h
      · rw [ite_eq_left left,eq _ left,tapeLeft left x,tapeLeft left y]
      rw [ite_eq_right left,ite_eq_right (by omega : ¬j < i),tapeRight (by omega) y]
    · have next := ((pushRightRun e.L.L).fork r).fork ((m.fork e.R.L.R).fork (e.R.R.minus m))
      obtain ⟨z,t,w,eq⟩ := ih sub a.right d.right
        ((c.before.left.ge e.R.R m (by omega)).right.after next).next
      have go := next.use w.again
      have load : Work b cutBody cutBoth _ (prepArgs (.pair (prependTag x.left x.right.left) z) (h+1) u) (0+cutTime u h+0) :=
        (e.R.R.ge m (by omega) (l.fork go)).fork e.R.L
      obtain ⟨run,ok⟩ := linkRun two cap a.left t (c.after load)
      refine ⟨_,ok,?_,?_⟩
      · exact Work.weaken (Work.enter ((Work.lit one).lt e.R.L.L lo (load.seq run)))
          (by unfold cutTime; rw [Nat.succ_mul]; omega)
      intro j hi
      rw [tapePair]
      by_cases left : j < width h
      · rw [ite_eq_left left,ite_eq_left (by omega : j < i),tapeLeft left x]
      rw [ite_eq_right left,eq _ (by omega),tapeRight (by omega) x,tapeRight (by omega) y]
      split <;> split <;> first | rfl | omega

def blankBody : Code :=
  let small := ((arg.L.quot (lit 2)).fork arg.R).seq .again
  .test ((lit 1).less arg.L)
    (small.keep (((arg.L.fork arg.L).fork arg.R).seq link)) (lit 0)

def blankTape := Code.fn blankBody
def dim (H u : Nat) := V.pair (.num (width H)) (.num (width u))

theorem blankRun (two : 2 ≤ b.cap) (cap : width h ≤ b.cap)
    (hot : Seen Q b p blankTape (dim h u)) :
    ∃ x, LitTree Q b u h x ∧ (∀ j, tape h x j = []) ∧
      Work b p blankTape (dim h u) x (cutTime u h) := by
  have unit : 1 ≤ b.cap := by omega
  induction h with
  | zero =>
    have e := Work.same b blankBody (dim 0 u)
    exact ⟨.num 0,trivial,fun _ => rfl,Work.weaken
      (Work.enter ((Work.lit unit).ge e.L (Nat.le_refl _) Work.zero)) (by simp [cutTime])⟩
  | succ h ih =>
    have e := Work.same b blankBody (dim (h+1) u)
    have lo : 1 < width (h+1) := width_lt (Nat.succ_pos h)
    have m := (e.L.quot (Work.lit two)).out (congrArg V.num (width_half h))
    have c := hot.body.lt (Work.lit unit) e.L lo
    obtain ⟨y,t,k,w⟩ := ih (Nat.le_trans (width_mono (Nat.le_succ _)) cap)
      ((c.before.left.after (m.fork e.R)).next)
    have r := (m.fork e.R).use w.again
    have z := Work.same b blankBody (.pair y (dim (h+1) u))
    have load := (z.L.fork z.L).fork z.R
    obtain ⟨wire,holds⟩ := linkRun two cap t t ((c.after (r.fork e)).after load)
    refine ⟨_,holds,fun j => ?_,?_⟩
    · rw [tapePair]; split <;> exact k _
    exact Work.weaken (Work.enter ((Work.lit unit).lt e.L lo (r.keep (load.use wire))))
      (by unfold cutTime; rw [Nat.succ_mul]; omega)

def winAt : Code :=
  let k := arg.R.plus (lit 1)
  let read := fun (w : Code) => (w.fork (k.fork arg.L.R)).seq readCode
  (read arg.L.L.L).less (read arg.L.L.R)

def heads (H : Nat) (f g : Curve) := V.pair (.pair (tab H 0 f) (tab H 0 g)) (.num (width H))
def firstLead := bisectCode winAt
def leadCost (H : Nat) := bisectCost (H+1) (H+1+(H+1))

theorem leadRun {H : Nat} {f g : Curve} (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (uf : Up f) (ug : Up g) (af : Fits b f) (ag : Fits b g)
    (lf : f 0 = 0) (lg : g 0 = 0) (cross : CutWins f g) (p : Code) :
    ∃ k, First (fun i => f (i+1) < g (i+1)) 0 (width H) k ∧
      Work b p firstLead (bracket (heads H f g) 0 (width H)) (.num k) (leadCost H) := by
  apply bisect_work hp (Nat.zero_le _) cap (by rw [Nat.sub_zero]; exact width_lt (Nat.lt_succ_self _))
    (fun i j _ ij _ => cross _ _ (by omega))
  intro i _ lt
  have e := Work.same b (bisectBody winAt) (.pair (heads H f g) (.num i))
  have k := e.R.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega : i+1 ≤ b.cap)
  have l := read_work hp uf (af _) (s := 0) (show i+1 ≤ width H from lt) (bisectBody winAt)
  have r := read_work hp ug (ag _) (s := 0) (show i+1 ≤ width H from lt) (bisectBody winAt)
  rw [Nat.zero_add,lf,Nat.sub_zero] at l
  rw [Nat.zero_add,lg,Nat.sub_zero] at r
  exact ((e.L.L.L.fork (k.fork e.L.R)).use l).testLT ((e.L.L.R.fork (k.fork e.L.R)).use r)

end RangeLIS.Report

/-!
Attach attaining chains to the normalized score summaries.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

structure Exhibits (Q : Prop) (b : Budget) (H u : Nat) (w : List Nat) (a : Nat)
    (f : Curve) (v : V) : Prop where
  head : v.left = tab H 0 f
  tree : LitTree Q b u H v.right
  attains : ∀ j, j < width H →
    Chain w a (j+1) (tape H v.right j) ∧ (tape H v.right j).length = f (j+1)

variable {Q : Prop} {b : Budget} {p : Code} {H u a m c t : Nat}
  {w r : List Nat} {f : Curve} {v x y : V}

theorem Exhibits.transfer (d : Exhibits Q b H u w a f v) (sub : w.Sublist r) (low : c ≤ a) :
    Exhibits Q b H u r c f v :=
  ⟨d.head,d.tree,fun j lt => ⟨(d.attains j lt).1.emb sub low (Nat.le_refl _),(d.attains j lt).2⟩⟩

theorem Exhibits.dark (d : Exhibits Q b H u w a f v) : Exhibits False b H u w a f v :=
  ⟨d.head,d.tree.dark,d.attains⟩

theorem Exhibits.zero (z : Exhibits Q b H u w a (fun _ => 0) v) (r : List Nat) (m : Nat) :
    Exhibits Q b H u r m (fun _ => 0) v := by
  refine ⟨z.head,z.tree,?_⟩
  intro j lt
  have h := List.eq_nil_of_length_eq_zero (z.attains j lt).2
  rw [h]
  simp [Chain]

def blankArgs (H u : Nat) := V.pair (.num H) (dim H u)
def makeBlank := (arg.L.seq zerosCode).fork (arg.R.seq blankTape)
def emptyCost (H u : Nat) := H+1+cutTime u H

theorem makeBlankRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (s : Seen Q b p makeBlank (blankArgs H u)) :
    ∃ v, Exhibits Q b H u [] 0 (fun _ => 0) v ∧
      Work b p makeBlank (blankArgs H u) v (emptyCost H u) := by
  have e := Work.same b p (blankArgs H u)
  obtain ⟨x,h,eq,z⟩ := blankRun two cap (s.right.after e.R)
  have wt := e.L.use (zeros_work b p (by omega) H 0)
  refine ⟨.pair (emptyTab H) x,⟨rfl,h,?_⟩,wt.fork (e.R.use z)⟩
  intro j _
  simp [V.right,eq,Chain]

def showChain : Code :=
  let i := arg.R.minus (lit 1)
  .test arg.R (((arg.L.L.R.fork arg.L.R).fork i).seq readTape) (lit 0)

def chainArgs (x : V) (H u t : Nat) := V.pair (prepArgs x H u) (.num t)

theorem Exhibits.show (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (pos : 0 < u)
    (d : Exhibits True b H u w a f v) (zero : f 0 = 0) (le : t ≤ width H) (p : Code) :
    ∃ y, Trim y ∧ Chain w a t (letters y) ∧ (letters y).length = f t ∧
      Work b p showChain (chainArgs v H u t) y (levelCount H u) := by
  have e := Work.same b p (chainArgs v H u t)
  cases t with
  | zero =>
    refine ⟨.num 0,trivial,by simp [Chain,letters],zero.symm,?_⟩
    exact e.R.iszero (Work.zero.weaken (Nat.zero_le _))
  | succ t =>
    obtain ⟨y,h,eq,r⟩ := tapeRun two cap pos d.tree (show t < width H from le) p
    have k := e.R.minus (Work.lit (by omega : 1 ≤ b.cap))
    refine ⟨y,h,by rw [eq]; exact (d.attains t le).1,by rw [eq]; exact (d.attains t le).2,?_⟩
    exact e.R.nz (Nat.succ_ne_zero _) (((e.L.L.R.fork e.L.R).fork k).use r)

def combineArgs (x y : V) (H u : Nat) := prepArgs (.pair x y) H u

def fuse : Code :=
  let plain := arg.L.L.L.fork arg.L.R.L
  let caps := arg.L.L.R.fork arg.L.R.R
  let info := plain.fork arg.R.L
  let meet := (info.fork ((lit 0).fork arg.R.L)).seq firstLead
  (plain.seq combineCode).fork ((caps.fork (arg.R.fork meet)).seq cut)

def fuseCost (H u : Nat) := H+1+(leadCost H+cutTime u H)

theorem fuseRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (len : w.length ≤ b.cap)
    (l : Exhibits Q b H u w a (env w a m) x) (r : Exhibits Q b H u w m (env w m c) y)
    (am : a ≤ m) (mc : m ≤ c)
    (s : Seen Q b p fuse (combineArgs x y H u)) :
    ∃ v, Exhibits Q b H u w a (env w a c) v ∧
      Work b p fuse (combineArgs x y H u) v (fuseCost H u) := by
  have e := Work.same b p (combineArgs x y H u)
  have plain := (e.L.L.L.out l.head).fork (e.L.R.L.out r.head)
  obtain ⟨X,fx⟩ := Held.finite H 0 (env w a m)
  obtain ⟨Y,fy⟩ := Held.finite H 0 (env w m c)
  have left := plain.use (combine_work len am mc (fx.mono (List.subset_append_left X Y))
    (fy.extend X) p).1
  obtain ⟨k,first,wh⟩ := leadRun two cap (env_up w a m) (env_up w m c)
    (env_fits len _ _) (env_fits len _ _) (by simp) (by simp) (env_cross w a m c) p
  have meet := ((plain.fork e.R.L).fork (Work.zero.fork e.R.L)).use wh
  have start := (e.L.L.R.fork e.L.R.R).fork (e.R.fork meet)
  obtain ⟨z,lit,wz,eq⟩ := cutRun two cap l.tree r.tree (s.right.after start)
  refine ⟨.pair (tab H 0 (env w a c)) z,⟨rfl,lit,?_⟩,?_⟩
  · intro j hi
    simp only [V.right,eq j hi,env_split w am mc]
    by_cases lt : j < k
    · have win := first.skip j (Nat.zero_le _) lt
      rw [ite_eq_left lt,Nat.max_eq_left (Nat.le_of_not_lt win)]
      exact l.attains j hi
    have win := env_cross w a m c _ (j+1) (by omega : k+1 ≤ j+1) (first.hit (by omega))
    rw [ite_eq_right lt,Nat.max_eq_right (Nat.le_of_lt win)]
    exact (r.transfer (List.Sublist.refl _) am).attains j hi
  exact (left.fork (start.seq wz)).weaken (by unfold fuseCost; omega)

/-- At cap t below z the new row still displays the empty word.
At every larger cap and at z itself we prepend z. -/
def firstLetter : Code :=
  let z := arg.R.R
  let w := arg.L.R
  let both := w.fork ((z.fork w).seq prependTagCode)
  let tagged := (both.fork (arg.R.L.fork (z.minus (lit 1)))).seq cut
  ((arg.L.L.fork (z.fork arg.R.L.L)).seq setCode).fork tagged

def firstCost (H u : Nat) := H+1+cutTime u H

theorem firstRun {z : Nat} (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (len : (z::w).length ≤ b.cap) (lo : a < z) (hi : z ≤ width H)
    (old : Exhibits Q b H u w z (score w z) v)
    (s : Seen Q b p firstLetter (.pair v (.pair (dim H u) (.num z)))) :
    ∃ y, Exhibits Q b H u (z::w) a (start z w) y ∧
      Work b p firstLetter (.pair v (.pair (dim H u) (.num z))) y (firstCost H u) := by
  have e := Work.same b p (.pair v (.pair (dim H u) (.num z)))
  have fit : ∀ t, start z w t ≤ b.cap := fun t =>
    Nat.le_trans (start_le_score w lo t) (Nat.le_trans (score_length ..) len)
  obtain ⟨_,h⟩ := Held.finite H 0 (score w z)
  have change := (set_work (score_up w z) (start_up z w) (start_jump w z)
    fit two (by omega : 0 < z) (by simpa using hi) h p).1
  have plain := ((e.L.L.out old.head).fork (e.R.R.fork e.R.L.L)).use change
  have put := (e.R.R.fork e.L.R).use (tagRun ..)
  have load := (e.L.R.fork put).fork (e.R.L.fork (e.R.R.minus (Work.lit (by omega : 1 ≤ b.cap))))
  obtain ⟨x,t,k,eq⟩ := cutRun two cap old.tree (old.tree.push (x := .num z) trivial)
    (s.right.after load)
  refine ⟨.pair (tab H 0 (start z w)) x,⟨rfl,t,?_⟩,plain.fork (load.use k)⟩
  intro j lt
  have ⟨best,size⟩ := old.attains j lt
  rw [show (V.pair (tab H 0 (start z w)) x).right = x from rfl,eq _ lt,start]
  by_cases low : j < z-1
  · have zero := cap_zero w (by omega : j+1 ≤ z)
    have nil := List.eq_nil_of_length_eq_zero (size.trans zero)
    rw [ite_eq_left low,nil,ite_eq_right (by omega : ¬ z ≤ j+1)]
    simp [Chain]
  have ok : z ≤ j+1 := by omega
  rw [ite_eq_right low,ite_eq_left ok,tapeTag,letters,ite_eq_right (by omega : ¬ z = 0)]
  simp only [List.cons_append,List.nil_append,List.length_cons,size,and_true]
  refine ⟨best.1.cons_cons _,List.pairwise_cons.mpr ⟨fun i hi => (best.2.2 i hi).1,best.2.1⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|mem
  · exact ⟨lo,ok⟩
  exact ⟨Nat.lt_trans lo (best.2.2 i mem).1,(best.2.2 i mem).2⟩

end RangeLIS.Report
