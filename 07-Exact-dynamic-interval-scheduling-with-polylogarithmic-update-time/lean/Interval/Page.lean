module

public import Interval.Greedy

@[expose] public section

/-!
Sparse binary trees for an inclusive input interval. Empty and constant
subtrees have constant representation. Only one interval is stored at a
node of the end-key index for a given layer. The endpoints are implicit.
-/
namespace Interval

abbrev Entry := Option Out

inductive Page
  | flat (e : Entry)
  | fork (left right : Page)
deriving Inhabited, Repr

namespace Page

def mid (a b : Nat) := (a+b)/2

theorem halves {a b : Nat} (h : a < b) : a ≤ mid a b ∧ mid a b < b := by
  unfold mid
  omega

theorem half_size {a b d : Nat} (h : b < a + 2^(d+1)) :
    mid a b < a + 2^d ∧ b < mid a b + 1 + 2^d := by
  unfold mid
  rw [Nat.pow_succ] at h
  omega

def live : Page → Bool
  | .flat none => false
  | _ => true

def glue (l r : Page) : Page :=
  if l.live || r.live then .fork l r else .flat none

def lo : Page → Page
  | .fork l _ => l
  | .flat e => .flat e

def hi : Page → Page
  | .fork _ r => r
  | .flat e => .flat e

def get : Page → Nat → Nat → Nat → Entry
  | .flat e, _, _, _ => e
  | .fork l r, a, b, x =>
    if x ≤ mid a b then l.get a (mid a b) x else r.get (mid a b + 1) b x

def well : Page → Nat → Nat → Prop
  | .flat _, _, _ => True
  | .fork l r, a, b => a < b ∧ (l.live || r.live) = true ∧
    l.well a (mid a b) ∧ r.well (mid a b + 1) b

/-- Full coverage and disjointness are both stopping rules. -/
def hit : Page → Nat → Nat → Nat → Nat → Bool
  | .flat e, a, b, p, q => decide (p ≤ b ∧ a ≤ q) && e.isSome
  | .fork l r, a, b, p, q =>
    if q < a ∨ b < p then false
    else if p ≤ a ∧ b ≤ q then true
    else l.hit a (mid a b) p q || r.hit (mid a b + 1) b p q

variable {l r t : Page} {a b x p q : Nat}

theorem well.glue (ab : a < b) (h : l.well a (mid a b))
    (k : r.well (mid a b+1) b) : (Page.glue l r).well a b := by
  unfold Page.glue
  split
  next hl => exact ⟨ab, hl, h, k⟩
  · trivial

theorem well.lo (h : t.well a b) : t.lo.well a (mid a b) := by
  cases t with
  | flat => trivial
  | fork => exact h.2.2.1

theorem well.hi (h : t.well a b) : t.hi.well (mid a b+1) b := by
  cases t with
  | flat => trivial
  | fork => exact h.2.2.2

theorem get_lo (t : Page) (e : x ≤ mid a b) :
    t.get a b x = t.lo.get a (mid a b) x := by
  cases t with
  | flat => rfl
  | fork => simp [get, lo, e]

theorem get_hi (t : Page) (e : mid a b < x) :
    t.get a b x = t.hi.get (mid a b + 1) b x := by
  cases t with
  | flat => rfl
  | fork => simp [get, hi, Nat.not_le_of_gt e]

theorem dead {t : Page} (h : t.live = false) : t = .flat none := by
  match t with
  | .flat none => rfl
  | .flat (some _) | .fork .. => contradiction

theorem glue_get (l r : Page) (a b x : Nat) :
    (glue l r).get a b x =
    if x ≤ mid a b then l.get a (mid a b) x else r.get (mid a b + 1) b x := by
  unfold glue
  split
  · rfl
  next no =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at no
    rw [dead no.1, dead no.2]
    simp [get]

theorem exists_live (ab : a ≤ b) (w : t.well a b) (lt : t.live = true) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ t.get a b x ≠ none := by
  induction t generalizing a b with
  | flat e =>
    cases e with
    | none => contradiction
    | some o => exact ⟨a, Nat.le_refl _, ab, by simp [get]⟩
  | fork l r il ir =>
    obtain ⟨ne, occ, wl, wr⟩ := w
    have hm := halves ne
    rcases Bool.or_eq_true_iff.mp occ with h | h
    · obtain ⟨x, ax, xm, ex⟩ := il hm.1 wl h
      exact ⟨x, ax, by omega, by rw [get, ite_eq_left xm]; exact ex⟩
    · obtain ⟨x, mx, xb, ex⟩ := ir hm.2 wr h
      exact ⟨x, by omega, xb, by rw [get, ite_eq_right (by omega)]; exact ex⟩

theorem hit_iff (ab : a ≤ b) (pq : p ≤ q) (wt : t.well a b) :
    t.hit a b p q = true ↔
    ∃ x, a ≤ x ∧ x ≤ b ∧ p ≤ x ∧ x ≤ q ∧ t.get a b x ≠ none := by
  induction t generalizing a b with
  | flat e =>
    cases e with
    | none => simp [hit, get]
    | some y =>
      simp [hit, get]
      constructor
      · intro h
        exact ⟨max a p, by omega, by omega, by omega, by omega⟩
      · rintro ⟨x, h⟩
        omega
  | fork l r il ir =>
    obtain ⟨ne, occ, wl, wr⟩ := wt
    have hm := halves ne
    rw [hit]
    split
    next h =>
      constructor
      · intro he; contradiction
      · rintro ⟨x, hx⟩; omega
    next h =>
      split
      next sub =>
        have w : (fork l r).well a b := ⟨ne, occ, wl, wr⟩
        obtain ⟨x, ax, xb, hx⟩ := exists_live ab w rfl
        exact iff_of_true rfl ⟨x, ax, xb, by omega, by omega, hx⟩
      next =>
        rw [Bool.or_eq_true, il hm.1 wl, ir hm.2 wr]
        constructor
        · rintro (⟨x, ax, xm, px, xq, hx⟩ | ⟨x, mx, xb, px, xq, hx⟩)
          · exact ⟨x, ax, by omega, px, xq, by rw [get, ite_eq_left xm]; exact hx⟩
          · exact ⟨x, by omega, xb, px, xq, by rw [get, ite_eq_right (by omega)]; exact hx⟩
        · rintro ⟨x, ax, xb, px, xq, hx⟩
          rw [get] at hx
          split at hx
          next xm => exact .inl ⟨x, ax, xm, px, xq, hx⟩
          next mx => exact .inr ⟨x, by omega, xb, px, xq, hx⟩

end Page
end Interval
