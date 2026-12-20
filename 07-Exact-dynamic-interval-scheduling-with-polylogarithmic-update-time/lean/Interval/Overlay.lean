module

public import Interval.Bisect

@[expose] public section

/-!
Relative transition tables. The boolean function identifying the batch and
the anchor lists are logical parameters, never read by the algorithm.
-/
namespace Interval

abbrev Fresh := Job → Bool

def Clean (p : Pool) (f : Fresh) (x : Nat) : Prop := ∀ i ∈ chosen p x, f i = false

def baseOf (f : Fresh) (p : Pool) : Pool := p.filter (fun j => !(f j))

def batchOf (f : Fresh) (p : Pool) : Pool := p.filter f

theorem Clean.drop {p : Pool} {f : Fresh} {x : Nat} (h : Clean p f x) :
    scan (baseOf f p) x = scan p x := by
  induction p generalizing x with
  | nil => rfl
  | cons i is ih =>
    unfold Clean at h
    rw [chosen] at h
    rw [scan]
    split at h
    next ix =>
      have nf := h i (by simp)
      have tail : Clean is f i.r := fun j hj => h j (List.mem_cons_of_mem _ hj)
      simp [baseOf, nf, scan, ix, show scan (is.filter (fun j => !f j)) i.r = _ from ih tail]
    next ix =>
      have t := ih (x := x) h
      unfold baseOf at *
      cases v : f i <;> simp [v, scan, ix, t]

theorem Clean.join {l r : Pool} {f : Fresh} {x : Nat}
    (h : Clean l f x) (k : Clean r f (scan l x).last) : Clean (l ++ r) f x := by
  intro i hi
  rw [chosen_append] at hi
  exact (List.mem_append.mp hi).elim (h i) (k i)

def Label (p : Pool) (f : Fresh) (ks : List Nat) (x : Nat) : Entry → Prop
  | none => Clean p f x
  | some y => y = scan p x ∧ 0 < y.count ∧ y.last ∈ ks

structure Overlay (B : Nat) (p : Pool) (f : Fresh) (as : List Nat) (t : Page) : Prop where
  well : t.well 0 B
  atPoint : ∀ x, x ≤ B → Label p f (imageOf p as) x (t.get 0 B x)

variable {B C : Nat} {l r p : Pool} {f : Fresh} {A D : List Nat}
  {a b : Nat} {s t : Page}

theorem Overlay.empty (B : Nat) (no : batchOf f p = []) : Overlay B p f [] (.flat none) := by
  refine ⟨by trivial, ?_⟩
  intro x _ i hi
  have m := (chosen_feasible p x).1 i hi
  cases e : f i with
  | false => rfl
  | true =>
    have n : i ∈ batchOf f p := List.mem_filter.mpr ⟨m, e⟩
    simp [no] at n

theorem Overlay.read (o : Overlay B p f A s) {x : Nat} (xb : x ≤ B) {v : Out}
    (hv : v = scan (baseOf f p) x) :
    (s.get 0 B x).getD v = scan p x := by
  have h := o.atPoint x xb
  cases e : s.get 0 B x <;> rw [e, Label] at h
  case none => exact hv.trans h.drop
  case some => exact h.1

theorem Overlay.mark (o : Overlay B p f A s) {x : Nat} (xb : x ≤ B)
    (h : s.get 0 B x ≠ none) :
    0 < (scan p x).count ∧ (scan p x).last ∈ imageOf p A := by
  have q := o.atPoint x xb
  cases e : s.get 0 B x with
  | none => contradiction
  | some y =>
    rw [e, Label] at q
    rw [← q.1]
    exact q.2

theorem Overlay.no_mark (o : Overlay B p f A s) (ab : a ≤ b)
    (h : s.hit 0 B a b = false) {x : Nat} (ax : a ≤ x) (xb : x ≤ b) (bound : x ≤ B) :
    Clean p f x := by
  have q := o.atPoint x bound
  have eq : s.get 0 B x = none := by
    apply Classical.byContradiction
    intro ne
    have := (Page.hit_iff (Nat.zero_le _) ab o.well).mpr ⟨x, Nat.zero_le _, bound, ax, xb, ne⟩
    simp [h] at this
  rw [eq, Label] at q
  exact q

theorem image_left {k : Nat} (h : k ∈ imageOf l A) (r : Pool) (D : List Nat) :
    (scan r k).last ∈ imageOf (l ++ r) (A ++ D) := by
  obtain ⟨x, m, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨x, List.mem_append.mpr (.inl m), by rw [scan_append]; rfl⟩

theorem image_right {k : Nat} (h : k ∈ imageOf r D) (A : List Nat)
    (le : Ends C l) (rd : ∀ a ∈ D, C ≤ a) :
    k ∈ imageOf (l ++ r) (A ++ D) := by
  obtain ⟨x, m, rfl⟩ := List.mem_map.mp h
  have e : Ends x l := fun i hi => Nat.le_trans (le i hi) (rd x m)
  exact List.mem_map.mpr ⟨x, List.mem_append.mpr (.inr m), by rw [scan_append, scan_after e]; rfl⟩

/-- The right test sees a span, which may contain unreachable intermediate
states. A false positive still supplies a valid anchor. -/
def composeTest (B C : Nat) (s t : Page) (L R : Transition) : Test := fun a b =>
  let i := L a
  let j := L b
  if i.count ≠ j.count then .divide else
    let u := R i.last
    let v := R j.last
    if u.count ≠ v.count then .divide else
    if s.hit 0 B a b || t.hit 0 C i.last j.last then
      if u.last = v.last then .paint (some (u.add i.count)) else .divide
    else .paint none

def Causes (left whole : Transition) (ks : List Nat) (x : Nat) : Prop :=
  Jump left x ∨ Jump whole x ∨ Cut whole ks x

structure JoinFacts (B C : Nat) (l r : Pool) (f : Fresh) (A D : List Nat)
    (s t : Page) (L R : Transition) : Prop where
  bc : B ≤ C
  le : Ends C l
  rd : ∀ a ∈ D, C ≤ a
  rl : Regular (scan l) B
  rr : Regular (scan r) C
  rp : Regular (scan (l ++ r)) B
  ol : Overlay B l f A s
  or' : Overlay C r f D t
  vl : ∀ x, x ≤ B → L x = scan l x
  vr : ∀ x, x ≤ C → R x = scan r x

variable {L R : Transition}

theorem JoinFacts.intersect (j : JoinFacts B C l r f A D s t L R)
    (ab : a ≤ b) (bb : b ≤ B)
    (lc : (scan l a).count = (scan l b).count)
    (rc : (scan r (scan l a).last).count = (scan r (scan l b).last).count)
    (hit : (s.hit 0 B a b || t.hit 0 C (scan l a).last (scan l b).last) = true) :
    0 < (scan l a).count + (scan r (scan l a).last).count ∧
    ∃ k ∈ imageOf (l ++ r) (A ++ D),
      (scan r (scan l a).last).last ≤ k ∧ k ≤ (scan r (scan l b).last).last := by
  have zm := (j.rl.between ab bb lc ab (Nat.le_refl _)).2.1
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  rcases Bool.or_eq_true_iff.mp hit with left | right
  · obtain ⟨x, _, xb, ax, xm, h⟩ := (Page.hit_iff (Nat.zero_le _) ab j.ol.well).mp left
    have marked := j.ol.mark xb h
    obtain ⟨cc, z₁, z₂⟩ := j.rl.between ab bb lc ax xm
    have bound := j.rr.between zm zc rc z₁ z₂
    exact ⟨by omega, _, image_left marked.2 r D, bound.2⟩
  · obtain ⟨z, _, zbound, z₁, z₂, h⟩ :=
      (Page.hit_iff (Nat.zero_le _) zm j.or'.well).mp right
    have marked := j.or'.mark zbound h
    have bound := j.rr.between zm zc rc z₁ z₂
    exact ⟨by omega, _, image_right marked.2 A j.le j.rd, bound.2⟩

theorem JoinFacts.certified (j : JoinFacts B C l r f A D s t L R) (old : Nat → Entry) :
    Certified B old (Label (l ++ r) f (imageOf (l ++ r) (A ++ D)))
      (Causes (scan l) (scan (l ++ r)) (imageOf (l ++ r) (A ++ D)))
      (composeTest B C s t L R) := by
  intro a b ab bb
  have ac := scan_last_le j.le (Nat.le_trans ab (Nat.le_trans bb j.bc))
  have zc := scan_last_le j.le (Nat.le_trans bb j.bc)
  simp only [composeTest, j.vl a (Nat.le_trans ab bb), j.vl b bb, j.vr _ ac, j.vr _ zc]
  split
  next diff =>
    obtain ⟨x, ax, xb, d⟩ := Score.boundary (g := fun x => (scan l x).count) ab diff
    exact ⟨x, ax, xb, .inl d⟩
  next h =>
    have lc := Decidable.of_not_not h
    have zm := (j.rl.between ab bb lc ab (Nat.le_refl _)).2.1
    split
    next diff =>
      have ne : (scan (l ++ r) a).count ≠ (scan (l ++ r) b).count := by
        rw [scan_append, scan_append]
        simp only [Out.add]
        omega
      obtain ⟨x, ax, xb, d⟩ := Score.boundary (g := fun x => (scan (l ++ r) x).count) ab ne
      exact ⟨x, ax, xb, .inr (.inl d)⟩
    next h' =>
      have rc := Decidable.of_not_not h'
      have pc : (scan (l ++ r) a).count = (scan (l ++ r) b).count := by
        simp only [scan_append, Out.add, lc, rc]
      split
      next hit =>
        obtain ⟨pos, k, km, ka, kb⟩ := j.intersect ab bb lc rc hit
        split
        next eq =>
          have y : (scan (l ++ r) a).last = (scan (l ++ r) b).last := by
            simpa only [scan_append, Out.add] using eq
          rw [Justified]
          intro x ax xb
          obtain ⟨cc, low, high⟩ := j.rp.between ab bb pc ax xb
          have fixed : scan (l ++ r) x = scan (l ++ r) a := by
            have yy : (scan (l ++ r) x).last = (scan (l ++ r) a).last := by omega
            exact Out.ext cc yy
          rw [Label, fixed, scan_append]
          exact ⟨rfl, pos, by
            have hk : (scan r (scan l a).last).last = k := by omega
            exact hk.symm ▸ km⟩
        next ne =>
          have span : (scan (l ++ r) a).last < (scan (l ++ r) b).last ∧
              (scan (l ++ r) a).last ≤ k ∧ k ≤ (scan (l ++ r) b).last := by
            simp only [scan_append, Out.add]; omega
          obtain ⟨x, ax, xb, xs⟩ := j.rp.crossing ab bb pc span
          exact ⟨x, ax, xb, .inr (.inr ⟨k, km, xs⟩)⟩
      next miss =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at miss
        rw [Justified]
        intro x ax xb
        have bound := j.rl.between ab bb lc ax xb
        exact (j.ol.no_mark ab miss.1 ax xb (Nat.le_trans xb bb)).join
          (j.or'.no_mark zm miss.2 bound.2.1 bound.2.2 (Nat.le_trans bound.2.2 zc))

end Interval
