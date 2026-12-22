module

public import Interval.Greedy

@[expose] public section

/-!
Adjacent changes instead of a bound on the number of intervals in the
entire greedy transition. These definitions are analytical. The algorithm
does not enumerate either the input coordinates or the set of witnesses.
-/
namespace Interval
namespace Score
open Classical

noncomputable def prefixCount (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | b+1 => prefixCount p b + if p b then 1 else 0

noncomputable def tally (p : Nat → Prop) (a b : Nat) : Nat :=
  prefixCount p b - prefixCount p a

variable {p q u : Nat → Prop} {a b c : Nat}

theorem nondec (p : Nat → Prop) (h : a ≤ b) : prefixCount p a ≤ prefixCount p b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step t _ ih => rw [prefixCount]; omega

@[simp] theorem same (p : Nat → Prop) (a : Nat) : tally p a a = 0 := Nat.sub_self _

theorem split (p : Nat → Prop) (ac : a ≤ c) (cb : c ≤ b) :
    tally p a b = tally p a c + tally p c b := by
  have := nondec p ac
  have := nondec p cb
  unfold tally
  omega

theorem step (p : Nat → Prop) (ab : a ≤ b) :
    tally p a (b+1) = tally p a b + if p b then 1 else 0 := by
  have := nondec p ab
  unfold tally
  rw [prefixCount]
  omega

theorem positive {x : Nat} (ax : a ≤ x) (xb : x < b) (hit : p x) : 0 < tally p a b := by
  have := nondec p ax
  have h := nondec p (show x+1 ≤ b from xb)
  rw [prefixCount, ite_eq_left hit] at h
  unfold tally
  omega

theorem mono (ab : a ≤ b) (h : ∀ x, a ≤ x → x < b → p x → q x) :
    tally p a b ≤ tally q a b := by
  induction ab with
  | refl => simp
  | @step t le ih =>
    rw [step p le, step q le]
    specialize ih (fun x ax xt => h x ax (by omega))
    specialize h t le (by omega)
    by_cases hp : p t
    · simp [hp, h hp, ih]
    · simp [hp]; omega

theorem union (p q : Nat → Prop) (ab : a ≤ b) :
    tally (fun x => p x ∨ q x) a b ≤ tally p a b + tally q a b := by
  induction ab with
  | refl => simp
  | @step t le ih =>
    rw [step _ le, step p le, step q le]
    by_cases hp : p t <;> by_cases hq : q t <;> simp [hp, hq] <;> omega

theorem empty (ab : a ≤ b) (h : ∀ x, a ≤ x → x < b → ¬p x) : tally p a b = 0 := by
  induction ab with
  | refl => simp
  | @step t le ih =>
    rw [step p le, ite_eq_right (h t le (by omega)), Nat.add_zero]
    exact ih (fun x ax xt => h x ax (by omega))

theorem gain (ab : a ≤ b) :
    tally (fun x => q x ∧ ¬p x) a b + tally p a b =
    tally (fun x => p x ∧ ¬q x) a b + tally q a b := by
  induction ab with
  | refl => simp
  | @step t le ih =>
    rw [step _ le, step p le, step _ le, step q le]
    by_cases hp : p t <;> by_cases hq : q t <;> simp [hp, hq] <;> omega

theorem telescope {f : Nat → Nat} (ab : a ≤ b)
    (cost : ∀ x, a ≤ x → x < b → f (x+1) + (if p x then 1 else 0) ≤ f x) :
    f b + tally p a b ≤ f a := by
  induction ab with
  | refl => simp
  | @step t le ih =>
    rw [step p le]
    specialize ih (fun x ax xt => cost x ax (by omega))
    have := cost t le (by omega)
    change f (t+1) + _ ≤ _
    omega

theorem boundary {g : Nat → Nat} (ab : a ≤ b) (ne : g a ≠ g b) :
    ∃ x, a ≤ x ∧ x < b ∧ g x ≠ g (x+1) := by
  induction ab with
  | refl => contradiction
  | @step t le ih =>
    by_cases h : g t = g t.succ
    · obtain ⟨x, ax, xt, diff⟩ := ih (by omega)
      exact ⟨x, ax, by omega, diff⟩
    · exact ⟨t, le, by omega, h⟩

end Score

open Score

abbrev Transition := Nat → Out

def Regular (f : Transition) (B : Nat) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → y ≤ B → Band (f x) (f y)

theorem regular_scan {s : Pool} {B : Nat} (sort : Sorted s) (lo : Starts B s) :
    Regular (scan s) B := fun _ _ xy yb => scan_band sort lo xy yb

def Jump (f : Transition) (x : Nat) : Prop := (f x).count ≠ (f (x+1)).count

def Across (f : Transition) (k x : Nat) : Prop :=
  (f x).count = (f (x+1)).count ∧
  (f x).last < (f (x+1)).last ∧ (f x).last ≤ k ∧ k ≤ (f (x+1)).last

def Cut (f : Transition) (ks : List Nat) (x : Nat) : Prop :=
  ∃ k ∈ ks, Across f k x

def scale (k y : Nat) : Nat := if y < k then 2 else if y = k then 1 else 0

def level (k : Nat) (o : Out) : Nat := 2 * o.count + scale k o.last

theorem scale_le (k y : Nat) : scale k y ≤ 2 := by unfold scale; repeat' first | split | omega

theorem scale_mono {x y : Nat} (k : Nat) (h : x ≤ y) : scale k y ≤ scale k x := by
  unfold scale
  repeat' first | split | omega

theorem scale_strict (k x y : Nat) (h : x ≤ y) :
    scale k y < scale k x ↔ x < y ∧ x ≤ k ∧ k ≤ y := by
  unfold scale
  repeat' first | split | omega

variable {f : Transition} {B a b : Nat}

theorem Regular.count (r : Regular f B) (ab : a ≤ b) (bb : b ≤ B) :
    (f b).count ≤ (f a).count ∧ (f a).count ≤ (f b).count + 1 := by
  have := r ab bb
  unfold Band at *
  omega

theorem Regular.between (r : Regular f B) (_ab : a ≤ b) (bb : b ≤ B)
    (eq : (f a).count = (f b).count) {x : Nat} (ax : a ≤ x) (xb : x ≤ b) :
    (f x).count = (f a).count ∧ (f a).last ≤ (f x).last ∧ (f x).last ≤ (f b).last := by
  have h₁ := r ax (Nat.le_trans xb bb)
  have h₂ := r xb bb
  unfold Band at *
  omega

theorem Regular.jump_le (r : Regular f B) :
    tally (Jump f) 0 B ≤ 1 := by
  have rate := r.count (Nat.zero_le B) (Nat.le_refl _)
  have bill : (f B).count + tally (Jump f) 0 B ≤ (f 0).count := by
    apply telescope (f := fun x => (f x).count) (Nat.zero_le _)
    intro x _ xb
    have := r.count (show x ≤ x+1 by omega) (show x+1 ≤ B from xb)
    unfold Jump
    split <;> omega
  omega

theorem Regular.across_le (r : Regular f B) (k : Nat) :
    tally (Across f k) 0 B ≤ 4 := by
  have rate := r.count (Nat.zero_le B) (Nat.le_refl _)
  have bill : level k (f B) + tally (Across f k) 0 B ≤ level k (f 0) := by
    apply telescope (f := fun x => level k (f x)) (Nat.zero_le _)
    intro x _ xb
    unfold level
    split
    next h =>
      obtain ⟨e, lt, lo, hi⟩ := h
      have := (scale_strict k _ _ (Nat.le_of_lt lt)).mpr ⟨lt, lo, hi⟩
      omega
    · rcases r (show x ≤ x+1 by omega) (show x+1 ≤ B from xb) with ⟨_, h⟩ | ⟨_, _⟩
      · have := scale_mono k h
        omega
      · have := scale_le k (f (x+1)).last
        omega
  have := scale_le k (f 0).last
  unfold level at bill
  omega

theorem Regular.cuts_le (r : Regular f B) (ks : List Nat) :
    tally (Cut f ks) 0 B ≤ 4 * ks.length := by
  induction ks with
  | nil =>
    rw [Score.empty (Nat.zero_le _) (by simp [Cut])]
    exact Nat.zero_le _
  | cons k ks ih =>
    have h : tally (Cut f (k :: ks)) 0 B ≤
        tally (fun x => Across f k x ∨ Cut f ks x) 0 B := by
      apply Score.mono (Nat.zero_le _)
      intro x _ _ hx
      obtain ⟨q, mem, ac⟩ := hx
      rcases List.mem_cons.mp mem with rfl | m
      · exact .inl ac
      · exact .inr ⟨q, m, ac⟩
    have := Score.union (Across f k) (Cut f ks) (Nat.zero_le B)
    have := r.across_le k
    rw [List.length_cons]
    omega

theorem Regular.crossing (r : Regular f B) (ab : a ≤ b) (bb : b ≤ B)
    (eq : (f a).count = (f b).count) {k : Nat}
    (span : (f a).last < (f b).last ∧ (f a).last ≤ k ∧ k ≤ (f b).last) :
    ∃ x, a ≤ x ∧ x < b ∧ Across f k x := by
  have strict := (scale_strict k _ _ (Nat.le_of_lt span.1)).mpr span
  obtain ⟨x, ax, xb, diff⟩ :=
    Score.boundary (g := fun x => scale k (f x).last) ab (Nat.ne_of_gt strict)
  have c1 := r.between ab bb eq ax (Nat.le_of_lt xb)
  have c2 := r.between ab bb eq (show a ≤ x+1 by omega) (show x+1 ≤ b from xb)
  have xx := r (show x ≤ x+1 by omega) (show x+1 ≤ B by omega)
  have yl : (f x).last ≤ (f (x+1)).last := by unfold Band at xx; omega
  have := scale_mono k yl
  exact ⟨x, ax, xb, c1.1.trans c2.1.symm, (scale_strict k _ _ yl).mp (by omega)⟩

def imageOf (p : Pool) (anchors : List Nat) : List Nat :=
  anchors.map fun a => (scan p a).last

theorem has_image {p : Pool} {as : List Nat} {a : Nat} (m : a ∈ as) :
    (scan p a).last ∈ imageOf p as :=
  List.mem_map.mpr ⟨a, m, rfl⟩

/-- Ghost anchoring preserves prior terminal witnesses, including stale ones. -/
theorem image_persists {l : Pool} {j : Job} {r : Pool}
    (h : Ends j.r l) {A A' : List Nat} (keep : A ⊆ A') (ghost : j.r ∈ A') :
    imageOf (l ++ j :: r) A ⊆ imageOf (l ++ r) A' := by
  intro y hy
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp hy
  rcases scan_delete l j r x with ⟨_, same⟩ | ⟨eq, _⟩
  · exact List.mem_map.mpr ⟨j.r, ghost, (scan_ghost r h).trans same.symm⟩
  · exact List.mem_map.mpr ⟨x, keep mx, by rw [eq]⟩

def Lost (f g : Transition) (ks ts : List Nat) (x : Nat) : Prop :=
  Cut f ks x ∧ ¬ Cut g ts x

def Gain (f g : Transition) (ks ts : List Nat) (x : Nat) : Prop :=
  Cut g ts x ∧ ¬ Cut f ks x

/-- The potential counts strict straddles only, so no charge at all for an
empty set of anchors. A lost straddle must also straddle the old terminal. -/
theorem Regular.gains_le {g : Transition} (r : Regular f B) {ks ts : List Nat}
    (persist : ks ⊆ ts) {y : Nat} (stable : ∀ x, x ≤ B → (f x).last ≠ y → f x = g x) :
    tally (Gain f g ks ts) 0 B + tally (Cut f ks) 0 B ≤
      tally (Cut g ts) 0 B + 4 := by
  have loss : tally (Lost f g ks ts) 0 B ≤ tally (Across f y) 0 B := by
    apply Score.mono (Nat.zero_le _)
    intro x _ xb hx
    obtain ⟨⟨k, m, ac⟩, gone⟩ := hx
    by_cases l : (f x).last = y
    · exact ⟨ac.1, ac.2.1, by omega, by have := ac.2.1; omega⟩
    by_cases h : (f (x+1)).last = y
    · exact ⟨ac.1, ac.2.1, by have := ac.2.1; omega, by omega⟩
    apply False.elim
    apply gone
    refine ⟨k, persist m, ?_⟩
    unfold Across
    rw [← stable x (by omega) l, ← stable (x+1) xb h]
    exact ac
  have eq := Score.gain (p := Cut f ks) (q := Cut g ts) (Nat.zero_le B)
  change tally (Gain f g ks ts) 0 B + _ = tally (Lost f g ks ts) 0 B + _ at eq
  have := r.across_le y
  omega

/-- Reserve released when new cuts appear. -/
noncomputable def slack (B : Nat) (f : Transition) (ks : List Nat) : Nat :=
  4 * ks.length - tally (Cut f ks) 0 B

theorem Regular.release {g : Transition} (r : Regular f B) (r' : Regular g B)
    {ks ts : List Nat} (persist : ks ⊆ ts) (room : ts.length ≤ ks.length + 1)
    {y : Nat} (stable : ∀ x, x ≤ B → (f x).last ≠ y → f x = g x) :
    tally (Gain f g ks ts) 0 B + slack B g ts ≤ slack B f ks + 8 := by
  have := r.gains_le persist stable
  have := r'.cuts_le ts
  unfold slack
  omega

end Interval
