module

public import Interval.Primitives

@[expose] public section

/-!
Structural tick recurrences for the table maintenance program. They read
the same branch conditions as the program. Creating a view of the left or
right stack is charged by the stack length. In a conditional inside a
single test we may also count the skipped probes.
-/
namespace Interval.Meter

def testTicks (d a h : Nat) (s : Stack) (l r : Patch) (x y : Nat) : Nat :=
  let b := limit d a
  let c := limit d (a+2^h)
  let lo := l :: sl s
  let hi := r :: sr s
  let z := (peek b lo x).last
  let u := (peek b lo y).last
  4 + 2 * s.length +
  peekTicks b x lo + peekTicks b y lo +
  peekTicks c z hi + peekTicks c u hi +
  hitTicks l.top 0 b x y + hitTicks r.top 0 c z u

def editTicks (d a h : Nat) (s u : Stack) (old l r : Patch) (x y : Nat) : Nat :=
  peekTicks (limit d a) x (old :: s) + peekTicks (limit d a) y (old :: s) +
  testTicks d a h u l r x y

variable {d a h : Nat} {s u : Stack} {l r old : Patch}

theorem test_le (a x y : Nat) (rs : readyStack d (h+1) s)
    (len : s.length ≤ d+2) (rl : ready d h l) (rr : ready d h r) :
    testTicks d a h s l r x y ≤ 48 * price d := by
  let b := limit d a
  let c := limit d (a+2^h)
  let lo := l :: sl s
  let hi := r :: sr s
  let z := (peek b lo x).last
  let v := (peek b lo y).last
  have ll : lo.length ≤ d+3 := by simp [lo, sl]; omega
  have lh : hi.length ≤ d+3 := by simp [hi, sr]; omega
  have := peek_le b x (rs.lo.push rl) ll
  have := peek_le b y (rs.lo.push rl) ll
  have := peek_le c z (rs.hi.push rr) lh
  have := peek_le c v (rs.hi.push rr) lh
  have := hitTicks_le 0 b x y rl.page
  have := hitTicks_le 0 c z v rr.page
  have := width_le_price d
  unfold testTicks
  simp only [b,c,z,v,lo,hi] at *
  omega

theorem edit_le (a x y : Nat) (rs : readyStack d (h+1) s)
    (ru : readyStack d (h+1) u)
    (ls : s.length ≤ d+2) (lu : u.length ≤ d+2)
    (ro : ready d (h+1) old) (rl : ready d h l) (rr : ready d h r) :
    editTicks d a h s u old l r x y ≤ 62 * price d := by
  have ll : (old :: s).length ≤ d+3 := by rw [List.length_cons]; omega
  have := peek_le (limit d a) x (rs.push ro) ll
  have := peek_le (limit d a) y (rs.push ro) ll
  have := test_le a x y ru lu rl rr
  unfold editTicks
  omega

def bisectTicks (test : Test) (charge : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, a, b => 1 + charge a b
  | h+1, a, b =>
    1 + charge a b +
    match test a b with
    | .keep | .paint _ => 0
    | .divide =>
      let m := Page.mid a b
      bisectTicks test charge h a m + bisectTicks test charge h (m+1) b

theorem bisect_le (test : Test) (charge : Nat → Nat → Nat) (h a b : Nat) (t : Page)
    (rate : ∀ x y, charge x y ≤ 62 * price d) :
    bisectTicks test charge h a b ≤
      64 * price d * (bisect test h a b t).visits := by
  have unit := width_le_price d
  induction h generalizing a b t with
  | zero =>
    have := rate a b
    rw [bisectTicks, bisect]
    cases test a b <;> simp only [Nat.mul_one] <;> omega
  | succ h ih =>
    have := rate a b
    rw [bisectTicks, bisect]
    cases test a b
    case keep => simp only [Nat.mul_one]; omega
    case paint => simp only [Nat.mul_one]; omega
    case divide =>
      have l := ih a (Page.mid a b) t.lo
      have r := ih (Page.mid a b+1) b t.hi
      change 1 + charge a b + (bisectTicks test charge h a (Page.mid a b) +
        bisectTicks test charge h (Page.mid a b+1) b) ≤ _
      simp only [Nat.mul_add, Nat.mul_one] at l r ⊢
      omega

def singleTicks (d B : Nat) (i : Job) : Nat :=
  bisectTicks (leafTest i) (fun _ _ => 1) d 0 B

def buildTicks (d a : Nat) : Nat → Pool → Stack → Nat
  | _, [], _ => 1
  | 0, i :: _, _ => 1 + singleTicks d (limit d a) i
  | h+1, i :: is, s =>
    let xs := i :: is
    let m := a + 2^h
    let ls := low d m xs
    let rs := high d m xs
    let tl := build d a h ls (sl s)
    let tr := build d m h rs (sr s)
    4 + 6 * xs.length + 2 * s.length + buildTicks d a h ls (sl s) +
    buildTicks d m h rs (sr s) +
    bisectTicks (makeTest d a h s tl.patch tr.patch) (testTicks d a h s tl.patch tr.patch)
      d 0 (limit d a)

theorem build_ready (d a h : Nat) (xs : Pool) (s : Stack) :
    ready d h (build d a h xs s).patch := by
  induction h generalizing a xs s with
  | zero =>
    cases xs with
    | nil => exact ready.empty ..
    | cons i is => exact bisect_shallow (leafTest i) d 0 (limit d a) (.flat none) True.intro
  | succ h ih =>
    cases xs with
    | nil => exact ready.empty ..
    | cons i is =>
      rw [build]
      exact ⟨bisect_shallow _ _ _ _ _ True.intro, ih .., ih ..⟩

theorem build_le (a : Nat) (xs : Pool) (rs : readyStack d h s) (len : s.length ≤ d+2) :
    buildTicks d a h xs s ≤ 64 * price d * (build d a h xs s).work := by
  have unit := width_le_price d
  induction h generalizing a xs s with
  | zero =>
    cases xs with
    | nil => simp only [buildTicks, build, Nat.mul_one]; omega
    | cons i is =>
      have := bisect_le (d := d) (leafTest i) (fun _ _ => 1) d 0
        (limit d a) (.flat none) (by intros; simp only; omega)
      simp only [buildTicks, build, singletonPage, singleTicks, Nat.mul_add, Nat.mul_one]
      omega
  | succ h ih =>
    cases xs with
    | nil => simp only [buildTicks, build, Nat.mul_one]; omega
    | cons i is =>
      let xs := i :: is
      let m := a + 2^h
      let ls := low d m xs
      let rs' := high d m xs
      let L := (build d a h ls (sl s)).patch
      let R := (build d m h rs' (sr s)).patch
      have subl := ih a ls rs.lo (by simpa [sl] using len)
      have subr := ih m rs' rs.hi (by simpa [sr] using len)
      have page := bisect_le (d := d) (makeTest d a h s L R) (testTicks d a h s L R)
        d 0 (limit d a) (.flat none) (by
          intro x y
          have := test_le a x y rs len (build_ready d a h ls (sl s)) (build_ready d m h rs' (sr s))
          unfold L R
          omega)
      have scan := Nat.mul_le_mul_right xs.length (show 6 ≤ 64*price d by omega)
      simp only [buildTicks, build, Nat.mul_add, Nat.mul_one]
      simp only [L, R, ls, rs', xs, m] at subl subr page scan
      omega

def rejoinTicks (d a h : Nat) (old : Patch) (s u : Stack)
    (l r : Patch) (y : Nat) : Nat :=
  let b := limit d a
  let test := reviseTest (peek b (old :: s)) y (makeTest d a h u l r)
  bisectTicks test (editTicks d a h s u old l r) d 0 b

def reviseTicks (d a : Nat) : Nat → Job → Patch → Stack → Stack → Nat
  | 0, _, _, _, _ => 1
  | h+1, j, z, s, u =>
    let m := a + 2^h
    let overhead := 6 + 2*s.length + 2*u.length
    if addr d j < m then
      let l := revise d a h j z.left (sl s) (sl u)
      let y := (peek (limit d m) (z.right :: sr u) l.terminal).last
      overhead + reviseTicks d a h j z.left (sl s) (sl u) +
        peekTicks (limit d m) l.terminal (z.right :: sr u) +
        rejoinTicks d a h z s u l.patch z.right y
    else
      let r := revise d m h j z.right (sr s) (sr u)
      overhead + reviseTicks d m h j z.right (sr s) (sr u) +
        rejoinTicks d a h z s u z.left r.patch r.terminal

theorem recombine_ready (a : Nat) (s u : Stack) (y w : Nat)
    (ro : ready d (h+1) old) (rl : ready d h l) (rr : ready d h r) :
    ready d (h+1) (recombine d a h old s u l r y w).patch :=
  ⟨bisect_shallow _ _ _ _ _ ro.page, rl, rr⟩

theorem revise_ready (a : Nat) (s u : Stack) (j : Job) (ro : ready d h old) :
    ready d h (revise d a h j old s u).patch := by
  induction h generalizing a old s u with
  | zero => exact ready.empty ..
  | succ h ih =>
    simp only [revise]
    split
    · exact recombine_ready _ _ _ _ _ ro (ih _ _ _ ro.2.1) ro.2.2
    · exact recombine_ready _ _ _ _ _ ro ro.2.1 (ih _ _ _ ro.2.2)

theorem rejoin_le (a y : Nat) (ro : ready d (h+1) old) (rl : ready d h l) (rr : ready d h r)
    (rs : readyStack d (h+1) s) (ru : readyStack d (h+1) u)
    (ls : s.length ≤ d+2) (lu : u.length ≤ d+2) :
    rejoinTicks d a h old s u l r y ≤ 64 * price d *
      (bisect (reviseTest (peek (limit d a) (old :: s)) y (makeTest d a h u l r))
        d 0 (limit d a) old.top).visits :=
  bisect_le _ _ _ _ _ _ (fun x y => edit_le a x y rs ru ls lu ro rl rr)

theorem revise_le (a : Nat) (j : Job) (ro : ready d h old)
    (rs : readyStack d h s) (ru : readyStack d h u)
    (ls : s.length ≤ d+2) (lu : u.length ≤ d+2) :
    reviseTicks d a h j old s u ≤ 64 * price d * (revise d a h j old s u).work := by
  have unit := width_le_price d
  induction h generalizing a old s u with
  | zero => simp only [reviseTicks, revise, Nat.mul_one]; omega
  | succ h ih =>
    let m := a + 2^h
    simp only [reviseTicks, revise]
    split
    next test =>
      let changed := revise d a h j old.left (sl s) (sl u)
      let y := (peek (limit d m) (old.right :: sr u) changed.terminal).last
      have sub := ih a ro.2.1 rs.lo ru.lo (by simpa [sl] using ls) (by simpa [sl] using lu)
      have read := peek_le (limit d m) changed.terminal (ru.hi.push ro.2.2)
        (by simp [sr]; omega)
      have merge := rejoin_le a y ro (revise_ready a (sl s) (sl u) j ro.2.1) ro.2.2 rs ru ls lu
      simp only [recombine, Nat.mul_add, Nat.mul_one]
      simp only [y, m, changed] at merge read
      omega
    next test =>
      let changed := revise d m h j old.right (sr s) (sr u)
      have sub := ih m ro.2.2 rs.hi ru.hi (by simpa [sr] using ls) (by simpa [sr] using lu)
      have merge := rejoin_le a changed.terminal ro ro.2.1
        (revise_ready m (sr s) (sr u) j ro.2.2) rs ru ls lu
      simp only [recombine, Nat.mul_add, Nat.mul_one]
      simp only [changed, m] at merge sub
      omega

end Interval.Meter
