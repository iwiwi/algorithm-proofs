module

public import Interval.Machine

@[expose] public section

/-!
A finer cost semantics for the executable. One tick is a constant-size
record/word step (a case, a range comparison, or a list step).
Costs below use eager upper counts. In particular both branches of an
or-test may be billed even if one suffices. There is no unit-cost operation
on an arbitrarily large tree or list.
-/
namespace Interval
namespace Meter

def shallow : Page → Nat → Prop
  | .flat _, _ => True
  | .fork .., 0 => False
  | .fork t u, h+1 => shallow t h ∧ shallow u h

variable {t : Page} {h d a b x : Nat}

theorem shallow_of_well (w : t.well a b) (size : b < a + 2^d) : shallow t d := by
  induction t generalizing a b d with
  | flat => exact True.intro
  | fork l r il ir =>
    obtain ⟨ne, _, wl, wr⟩ := w
    cases d with
    | zero => simp at size; omega
    | succ d =>
      have h := Page.half_size size
      exact ⟨il wl h.1, ir wr h.2⟩

theorem bisect_shallow (test : Test) (d a b : Nat) (t : Page) (wt : shallow t d) :
    shallow (bisect test d a b t).page d := by
  induction d generalizing a b t with
  | zero =>
    rw [bisect]
    cases test a b <;> first | exact wt | exact True.intro
  | succ d ih =>
    rw [bisect]
    cases test a b
    case keep => exact wt
    case paint => exact True.intro
    case divide =>
      have lo : shallow t.lo d := by cases t <;> first | exact True.intro | exact wt.1
      have hi : shallow t.hi d := by cases t <;> first | exact True.intro | exact wt.2
      simp only [Page.glue]
      split
      · exact ⟨ih _ _ _ lo, ih _ _ _ hi⟩
      · exact True.intro

def getTicks : Page → Nat → Nat → Nat → Nat
  | .flat _, _, _, _ => 1
  | .fork t u, a, b, x =>
    let m := Page.mid a b
    1 + if x ≤ m then getTicks t a m x else getTicks u (m+1) b x

theorem getTicks_le (a b x : Nat) (h : shallow t d) : getTicks t a b x ≤ d+1 := by
  induction t generalizing d a b with
  | flat => simp [getTicks]
  | fork l r il ir =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      simp only [getTicks]
      split
      · have := il a (Page.mid a b) h.1
        omega
      · have := ir (Page.mid a b+1) b h.2
        omega

def hitTicks : Page → Nat → Nat → Nat → Nat → Nat
  | .flat _, _, _, _, _ => 1
  | .fork l r, a, b, p, q =>
    if q < a ∨ b < p ∨ (p ≤ a ∧ b ≤ q) then 1
    else 1 + hitTicks l a (Page.mid a b) p q + hitTicks r (Page.mid a b+1) b p q

def boundary (a b c : Nat) := if a < c ∧ c ≤ b then 1 else 0

def edges (a b p q : Nat) := boundary a b p + boundary a b (q+1)

theorem boundary_sum (a m b c : Nat) (am : a ≤ m) (mb : m < b) :
    boundary a m c + boundary (m+1) b c ≤ boundary a b c := by
  unfold boundary
  repeat' first | split | omega

theorem edges_sum (a m b p q : Nat) (am : a ≤ m) (mb : m < b) :
    edges a m p q + edges (m+1) b p q ≤ edges a b p q :=
  by
    have := boundary_sum a m b p am mb
    have := boundary_sum a m b (q+1) am mb
    unfold edges
    omega

theorem hitTicks_edges (a b p q : Nat) (h : shallow t d) :
    hitTicks t a b p q ≤ 1 + 2 * (d * edges a b p q) := by
  induction t generalizing a b d with
  | flat => simp [hitTicks]
  | fork l r il ir =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      rw [hitTicks]
      split
      · exact Nat.le_add_right _ _
      next partialRange =>
        obtain ⟨am, mb⟩ := Page.halves (show a < b by omega)
        have one : 0 < edges a b p q := by
          unfold edges boundary
          repeat' first | split | omega
        have left := il a (Page.mid a b) h.1
        have right := ir (Page.mid a b+1) b h.2
        have sum := Nat.mul_le_mul_left d (edges_sum _ _ _ p q am mb)
        rw [Nat.mul_add] at sum
        rw [Nat.succ_mul d]
        omega

theorem hitTicks_le (a b p q : Nat) (h : shallow t d) :
    hitTicks t a b p q ≤ 1 + 4*d := by
  have bill := hitTicks_edges a b p q h
  have cap : edges a b p q ≤ 2 := by
    unfold edges boundary
    repeat' first | split | omega
  have := Nat.mul_le_mul_left d cap
  omega

def ready (d : Nat) : Nat → Patch → Prop
  | 0, z => shallow z.top d
  | h+1, z => shallow z.top d ∧ ready d h z.left ∧ ready d h z.right

def readyStack (d h : Nat) (s : Stack) : Prop := ∀ z ∈ s, ready d h z

theorem ready.empty (d h : Nat) : ready d h .empty := by
  induction h with
  | zero => exact True.intro
  | succ h ih => exact ⟨True.intro, ih, ih⟩

theorem ready.page {z : Patch} (e : ready d h z) : shallow z.top d := by
  cases h with
  | zero => exact e
  | succ => exact e.1

variable {s : Stack} {z : Patch}

theorem readyStack.lo (e : readyStack d (h+1) s) : readyStack d h (sl s) := by
  intro z m
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
  exact (e x hx).2.1

theorem readyStack.hi (e : readyStack d (h+1) s) : readyStack d h (sr s) := by
  intro z m
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
  exact (e x hx).2.2

theorem readyStack.push (e : readyStack d h s) (r : ready d h z) :
    readyStack d h (z :: s) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | hl
  · exact r
  · exact e x hl

def peekTicks (B : Nat) (x : Nat) : Stack → Nat
  | [] => 1
  | z :: s => 1 + getTicks z.top 0 B x + peekTicks B x s

theorem peek_sum (B x : Nat) (r : readyStack d h s) :
    peekTicks B x s ≤ 1 + (d+2) * s.length := by
  induction s with
  | nil => simp [peekTicks]
  | cons z zs ih =>
    have small := getTicks_le 0 B x (r z (List.mem_cons_self ..)).page
    have rest := ih (fun i m => r i (List.mem_cons_of_mem _ m))
    rw [peekTicks, List.length_cons, Nat.mul_succ]
    omega

theorem width_le_price (d : Nat) : d+1 ≤ price d := by
  simpa [price] using Nat.pow_le_pow_right (n := d+1)
    (Nat.succ_pos d) (show 1 ≤ 2 by decide)

theorem peek_le (B x : Nat) (r : readyStack d h s) (len : s.length ≤ d+3) :
    peekTicks B x s ≤ 7 * price d := by
  have cap := Nat.mul_le_mul (show d+2 ≤ 2*(d+1) by omega)
    (show s.length ≤ 3*(d+1) by omega)
  have eq : 2*(d+1)*(3*(d+1)) = 6 * price d := by
    rw [Nat.mul_mul_mul_comm, price, Nat.pow_two]
  rw [eq] at cap
  have := width_le_price d
  have := peek_sum B x r
  omega

theorem layer_ready {p : Pool} {A : List Nat} {f : Fresh} {c : Nat}
    (zv : Zone d a h p) (e : Layer d a h p f z A c) : ready d h z := by
  induction h generalizing a p z A c with
  | zero => exact shallow_of_well e.overlay.well (by simpa using zv.width)
  | succ h ih =>
    have top := shallow_of_well (d := d) e.overlay.well (by simpa using zv.width)
    obtain ⟨_, _, _, _, _, _, el, er, _, _⟩ := e
    exact ⟨top, ih zv.lo el, ih zv.hi er⟩

def cleanFrames (d : Nat) (fs : Frames) : Prop :=
  readyStack d (height d) (patches fs) ∧ ∀ b ∈ fs, b.bag.well d

theorem clean_chain {fs : Frames} {p : Pool} {c : Nat} (ok : Chain d fs p c) :
    cleanFrames d fs := by
  induction fs generalizing p c with
  | nil => exact ⟨by simp [readyStack, patches], by simp⟩
  | cons b bs ih =>
    obtain ⟨zv, bw, f, A, cl, cb, tail, _, layer, _⟩ := ok
    obtain ⟨patchesOk, bagsOk⟩ := ih tail
    refine ⟨patchesOk.push (layer_ready zv layer), ?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact bw
    · exact bagsOk z m

/-- An eager cost for a bag build. Four list scans per internal node
cover the two filters and the work of constructing the sublists. -/
def packTicks (a : Nat) : Nat → Pool → Nat
  | _, [] => 1
  | 0, _ :: _ => 1
  | h+1, i :: is =>
    let m := a + 2^h
    let test := fun j : Job => decide (j.key < m)
    let xs := i :: is
    1 + 4*xs.length + packTicks a h (xs.filter test) +
      packTicks m h (xs.filter fun j => !test j)

theorem pack_le (a h : Nat) (p : Pool) :
    packTicks a h p ≤ 1 + 6*(h*p.length) := by
  induction h generalizing a p with
  | zero => cases p <;> simp [packTicks]
  | succ h ih =>
    cases p with
    | nil => simp [packTicks]
    | cons i is =>
      let m := a + 2^h
      let test := fun j : Job => decide (j.key < m)
      let xs := i :: is
      have sizes := (List.filter_append_perm test xs).length_eq
      rw [List.length_append] at sizes
      have sum := congrArg (fun n => h*n) sizes
      simp only [Nat.mul_add] at sum
      have := ih a (xs.filter test)
      have := ih m (xs.filter fun j => !test j)
      rw [packTicks, Nat.succ_mul h]
      have pos : xs.length > 0 := Nat.succ_pos _
      simp only [xs, test, m] at *
      omega

def takeTicks (k : Nat) : Bag → Nat
  | .empty | .item _ => 1
  | .fork m l r => 1 + if k < m then takeTicks k l else takeTicks k r

theorem take_le {t : Bag} (k : Nat) (w : t.well d) : takeTicks k t ≤ d+1 := by
  induction t generalizing d with
  | empty | item => simp [takeTicks]
  | fork m l r il ir =>
    cases d with
    | zero => exact False.elim w
    | succ d =>
      have := il w.2.1
      have := ir w.2.2.1
      rw [takeTicks]
      split <;> omega

def gatherTicks : Frames → Nat
  | [] => 1
  | b :: bs => 1 + b.bag.traverse + b.bag.items.length + gatherTicks bs

theorem gather_le {fs : Frames} (cl : cleanFrames d fs) :
    gatherTicks fs ≤ 1 + 2*fs.length + (3*d+1)*(members fs).length := by
  induction fs with
  | nil => simp [gatherTicks]
  | cons b bs ih =>
    have tail : cleanFrames d bs :=
      ⟨fun x m => cl.1 x (List.mem_cons_of_mem _ m),
       fun x m => cl.2 x (List.mem_cons_of_mem _ m)⟩
    have := ih tail
    have bill := Bag.traverse_le (cl.2 b (List.mem_cons_self ..))
    rw [gatherTicks, members, List.length_append, List.length_cons, Nat.mul_add (3*d+1),
      Nat.add_mul (3*d) 1 b.bag.items.length, Nat.one_mul]
    omega

end Meter
end Interval
