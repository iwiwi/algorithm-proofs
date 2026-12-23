module

public import Diameter.Boxes

@[expose] public section

/-!
# Correctness of canonical range searching

The payload answers an existence question about its canonical list.
We also charge for a two-level index when both coordinates are restricted.
-/

namespace Diameter.Range

variable {X A : Type} {xs ys : List X} {key : X → Nat} {pack : List X → Meter A}
  {f : A → Meter Bool} {P : X → Prop} {h a l u c d : Nat}

def Fits (key : X → Nat) (a s : Nat) (xs : List X) :=
  ∀ x ∈ xs, a ≤ key x ∧ key x < a+s

def Answers (pack : List X → Meter A) (xs : List X) (f : A → Meter Bool) (P : X → Prop) :=
  ∀ ys, ys.Sublist xs → ys ≠ [] → ((f (pack ys).out).out = true ↔ ∃ x ∈ ys, P x)

theorem Answers.sub (p : Answers pack xs f P) (s : ys.Sublist xs) : Answers pack ys f P :=
  fun zs h => p zs (h.trans s)

theorem Fits.sub {s : Nat} (p : Fits key a s xs) (ys' : ys.Sublist xs) : Fits key a s ys :=
  fun x m => p x (ys'.subset m)

/-- All witnesses in a fully contained node are usable. -/
theorem full {s : Nat} (ok : Fits key a s xs) (incl : l ≤ a ∧ a+s ≤ u) :
    (∃ x ∈ xs, P x) ↔ (∃ x ∈ xs, l ≤ key x ∧ key x < u ∧ P x) := by
  constructor
  · rintro ⟨x,m,px⟩
    have := ok x m
    exact ⟨x,m,by omega,by omega,px⟩
  · rintro ⟨x,m,_,_,px⟩
    exact ⟨x,m,px⟩

theorem disjoint {s : Nat} (ok : Fits key a s xs) (off : u ≤ l ∨ u ≤ a ∨ a+s ≤ l) :
    ¬ ∃ x ∈ xs, l ≤ key x ∧ key x < u ∧ P x := by
  rintro ⟨x,m,l',u',_⟩
  have := ok x m
  omega

theorem search_spec (l u : Nat) (ok : Fits key a (2^h) xs) (p : Answers pack xs f P) :
    (search f l u a (2^h) (make key pack a h xs).out).out = true ↔
      ∃ x ∈ xs, l ≤ key x ∧ key x < u ∧ P x := by
  induction h generalizing a xs with
  | zero =>
    cases xs with
    | nil => simp [make,search]
    | cons x xs =>
      have ans := p (x::xs) (.refl _) (by simp)
      rw [make,search]
      split
      next off => exact iff_of_false (by decide) (disjoint ok off)
      next nd =>
        split
        next incl => exact ans.trans (full ok incl)
        next nf => simp at nd nf; omega
  | succ h ih =>
    cases xs with
    | nil => simp [make,search]
    | cons x xs =>
      have ans := p (x::xs) (.refl _) (by simp)
      rw [make,search]
      split
      next off => exact iff_of_false (by decide) (disjoint ok off)
      split
      next incl => exact ans.trans (full ok incl)
      let m := a+2^h
      have lo : Fits key a (2^h) (lower key m (x::xs)) := by
        intro y hy
        obtain ⟨mem,lt⟩ := in_lower.mp hy
        exact ⟨(ok y mem).1,lt⟩
      have hi : Fits key m (2^h) (upper key m (x::xs)) := by
        intro y hy
        obtain ⟨mem,le⟩ := in_upper.mp hy
        have := (ok y mem).2
        rw [Nat.pow_succ] at this
        exact ⟨le,by unfold m; omega⟩
      have L := ih lo (p.sub (lower_sub _ _ _))
      have R := ih hi (p.sub (upper_sub _ _ _))
      unfold m at L R
      simp only [Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2),Bool.or_eq_true,L,R]
      constructor
      · rintro (⟨y,mem,v⟩ | ⟨y,mem,v⟩)
        · exact ⟨y,(in_lower.mp mem).1,v⟩
        · exact ⟨y,(in_upper.mp mem).1,v⟩
      · rintro ⟨y,mem,v⟩
        rcases Nat.lt_or_ge (key y) (a+2^h) with lt | le
        · exact .inl ⟨y,in_lower.mpr ⟨mem,lt⟩,v⟩
        · exact .inr ⟨y,in_upper.mpr ⟨mem,le⟩,v⟩

/-- A single simple bound, counting canonical queries and split frames. -/
def fee (d h : Nat) := cost d h 2

theorem ask_work (l u a h : Nat) (p : Uniform pack xs f d) :
    (search f l u a (2^h) (make key pack a h xs).out).work ≤ fee d h := by
  refine Nat.le_trans (search_work l u a h p) ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cuts_le ..)) _

def line (c h : Nat) := 1 + (c+4)*(h+1)

theorem make_linear (h a : Nat) (p : Linear pack xs c) :
    Linear (make key pack a h) xs (line c h) := by
  intro ys sub ne
  have pos : 1 ≤ ys.length := List.length_pos_iff.mpr ne
  rw [line,Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans (make_work h a (p.sub sub)) (Nat.add_le_add_right pos _)

/-- The two coordinates and their bit widths. In applications they are the
stored rank and the stored trial key, with an offset for signed keys. -/
structure Axis (X : Type) where
  coord : X → Nat
  bits : Nat

def Axis.valid (r : Axis X) (xs : List X) := Fits r.coord 0 (2^r.bits) xs

def Axis.store (r : Axis X) (b : List X → Meter A) := make r.coord b 0 r.bits

def Axis.query (r : Axis X) (q : A → Meter Bool) (l u : Nat) := search q l u 0 (2^r.bits)

def two (r t : Axis X) (b : List X → Meter A) := r.store (t.store b)

def test (r t : Axis X) (q : A → Meter Bool) (l u lo hi : Nat) :=
  r.query (t.query q lo hi) l u

theorem build_two (r t : Axis X) (p : Linear pack xs c) :
    ((two r t pack) xs).work ≤ 1 + (line c t.bits+4)*(r.bits+1)*xs.length :=
  make_work r.bits 0 (make_linear t.bits 0 p)

theorem work_two (r t : Axis X) (l u lo hi : Nat) (b : Uniform pack xs f d) :
    (test r t f l u lo hi (two r t pack xs).out).work ≤ fee (fee d t.bits) r.bits :=
  ask_work l u 0 r.bits (fun _ sub _ => ask_work lo hi 0 t.bits (b.sub sub))

theorem spec_two {r t : Axis X} (h1 : r.valid xs) (h2 : t.valid xs)
    (l u lo hi : Nat) (q : Answers pack xs f P) :
    (test r t f l u lo hi (two r t pack xs).out).out = true ↔
      ∃ x ∈ xs, l ≤ r.coord x ∧ r.coord x < u ∧ lo ≤ t.coord x ∧ t.coord x < hi ∧ P x :=
  search_spec l u h1 (fun _ sub _ => search_spec lo hi (h2.sub sub) (q.sub sub))

end Diameter.Range
