module

public import Coord.Integer

/-!
# Rectangle certificates for all local price tests

Every accepted leaf proves a closed rectangle. A split gives two closed
children, including their common boundary. The split point need not be
trusted. All leaf tests use natural numbers and the stated price tree.
-/
@[expose] public section
namespace Cells
open Polygon

structure Bound where
  index : Nat
  seg : Nat
  left : Nat
  right : Nat

def Bound.check (s : Bound) (k : Kind) (a b : Nat) : Bool :=
  let u := segment hTree s.seg
  supportTest k u s.index a s.left && supportTest k u s.index b s.right

def Bound.axis (s : Bound) (a b : Nat) : Axis :=
  ⟨loc a,loc b,cost s.left,cost s.right⟩

theorem Bound.sound {s : Bound} {k : Kind} {a b : Nat} (h : s.check k a b = true) :
    (s.axis a b).bounds k.price := by
  simp only [check,Bool.and_eq_true] at h
  exact support_bounds (segment_mem hTree s.seg) (supportTest_sound h.1) (supportTest_sound h.2)

structure Task where
  first : Kind
  second : Kind
  raw : Raw

def Task.proved (p : Task) (a b c d : Nat) : Prop :=
  Covers p.raw.test p.first.price p.second.price (loc a) (loc b) (loc c) (loc d)

theorem Task.proved.splitX {p : Task} {a b c d x : Nat}
    (hl : p.proved a x c d) (hr : p.proved x b c d) : p.proved a b c d :=
  Covers.splitX hl hr

theorem Task.proved.splitY {p : Task} {a b c d x : Nat}
    (hl : p.proved a b c x) (hr : p.proved a b x d) : p.proved a b c d :=
  Covers.splitY hl hr

def Task.verify (p : Task) (a b c d : Nat) (s t : Bound) (u : Bool) : Bool :=
  s.check p.first a b && t.check p.second c d &&
  cuts p.raw u a c s.left t.left && cuts p.raw u a d s.left t.right &&
  cuts p.raw u b c s.right t.left && cuts p.raw u b d s.right t.right

theorem Task.verify_sound {p : Task} {a b c d : Nat} {s t : Bound} {u : Bool}
    (h : p.verify a b c d s t u = true) : p.proved a b c d := by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,he⟩,hf⟩,hg⟩,hh⟩ := h
  have h1 := cuts_sound he
  have h2 := cuts_sound hf
  have h3 := cuts_sound hg
  have h4 := cuts_sound hh
  exact by_corners (g:=p.raw.test) (b:=u) (Bound.sound hx) (Bound.sound hy)
    ⟨h1.1,h2.1,h3.1,h4.1⟩ ⟨h1.2,h2.2,h3.2,h4.2⟩

inductive Tree where
  | endAt (s t : Bound) (u : Bool)
  | cutX (x : Nat) (l r : Tree)
  | cutY (x : Nat) (l r : Tree)

def Tree.check (p : Task) : Tree → Nat → Nat → Nat → Nat → Bool
  | .endAt s t u, a, b, c, d => p.verify a b c d s t u
  | .cutX x l r, a, b, c, d => l.check p a x c d && r.check p x b c d
  | .cutY x l r, a, b, c, d => l.check p a b c x && r.check p a b x d

theorem Tree.sound {p : Task} {a b c d : Nat} (t : Tree) (h : t.check p a b c d = true) :
    p.proved a b c d := by
  induction t generalizing a b c d with
  | endAt s t u => exact Task.verify_sound h
  | cutX x l r hl hr =>
    simp only [check,Bool.and_eq_true] at h
    exact Task.proved.splitX (hl h.1) (hr h.2)
  | cutY x l r hl hr =>
    simp only [check,Bool.and_eq_true] at h
    exact Task.proved.splitY (hl h.1) (hr h.2)

/-- The interface consumed by gate proofs. -/
def Claim (g : Test) (i j : Kind) (a b c d : Rat) : Prop :=
  ∀ p q r, a ≤ p → p ≤ b → c ≤ q → q ≤ d → p*q ≤ r → r ≤ p → r ≤ q →
    i.price p + j.price q ≤ g.fee.val p q r (p*q) + SplineCore.h (g.low.val p q r (p*q))
                                                   + SplineCore.h (g.high.val p q r (p*q))

theorem Task.to_claim {p : Task} {a b c d : Nat} (h : p.proved a b c d) {g : Test} {x y z t : Rat}
    (ht : p.raw.test = g) (ha : loc a = x) (hb : loc b = y) (hc : loc c = z) (hd : loc d = t) :
    Claim g p.first p.second x y z t := by
  subst ht ha hb hc hd
  intro u v r h1 h2 h3 h4 h5 h6 h7
  exact (h u v r h1 h2 h3 h4 h5 h6 h7).2.2

end Cells
