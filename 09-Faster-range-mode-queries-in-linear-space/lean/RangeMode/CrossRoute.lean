module

public import RangeMode.CrossMap

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

def Ordered (m : Nat) (x : Strip) :=
  ∀ i < m, ∀ j < m, i < j → (x i).id < (x j).id

theorem Ordered.inj {m : Nat} {x : Strip} (h : Ordered m x)
    {i j : Nat} (hi : i < m) (hj : j < m) (he : (x i).id = (x j).id) : i = j := by
  by_cases hl : i < j
  · have := h i hi j hj hl; omega
  by_cases hu : j < i
  · have := h j hj i hi hu; omega
  omega

abbrev Cursor := Nat × Nat

namespace Spec

def sliceAt (s : Spec) (x : Strip) (p : Nat) : Strip := fun i => x (pair s.w p i)
def edge (s : Spec) (x : Strip) (p : Nat) := (s.sliceAt x p (s.w-1)).id
def live (s : Spec) (p : Cursor) := decide (p.1 < s.B ∧ p.2 < s.B)

def advance (s : Spec) (x y : Strip) (p : Cursor) : Cursor :=
  if s.live p then
    if s.edge x p.1 ≤ s.edge y p.2 then (p.1+1,p.2) else (p.1,p.2+1)
  else p

/-- State before a step. Evaluated successively by retaining two cursors. -/
def pos (s : Spec) (x y : Strip) : Nat → Cursor
  | 0 => (0,0)
  | k+1 => s.advance x y (s.pos x y k)

def span (s : Spec) := s.B+s.B

theorem live_pos {s : Spec} {x y : Strip} {k : Nat} (h : s.live (s.pos x y k)) :
    (s.pos x y k).1+(s.pos x y k).2 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pos,advance] at h ⊢
    split
    · rename_i hv
      have := ih hv
      split <;> dsimp only <;> omega
    · rename_i hf; rw [ite_eq_right hf] at h; contradiction

theorem top_id {s : Spec} {x : Strip} (hx : Ordered s.m x)
    {p i : Nat} (hp : p < s.B) (hi : i < s.w) :
    (s.sliceAt x p i).id ≤ s.edge x p := by
  by_cases he : i = s.w-1
  · rw [he]; exact Nat.le_refl _
  have hw := s.hw
  exact Nat.le_of_lt (hx _ (pair_lt hp hi) _ (pair_lt hp (by omega : s.w-1 < s.w))
    (by unfold pair; omega))

theorem prev_id {s : Spec} {x : Strip} (hx : Ordered s.m x)
    {p q i : Nat} (hp : p < s.B) (hi : i < s.w) (hq : q < p) :
    s.edge x q < (s.sliceAt x p i).id := by
  have hw := s.hw
  have h := Nat.mul_le_mul_right s.w (show q+1 ≤ p from hq)
  rw [Nat.succ_mul] at h
  exact hx _ (pair_lt (Nat.lt_trans hq hp) (by omega : s.w-1 < s.w))
    _ (pair_lt hp hi) (by unfold pair; omega)

/-- Two matching lanes must be jointly present at the step numbered
by the sum of their chunk indices. -/
theorem crosses {s : Spec} {x y : Strip} (hx : Ordered s.m x) (hy : Ordered s.m y)
    {p q i j : Nat} (hp : p < s.B) (hq : q < s.B) (hi : i < s.w) (hj : j < s.w)
    (he : (s.sliceAt x p i).id = (s.sliceAt y q j).id) :
    p+q < s.span ∧ s.pos x y (p+q) = (p,q) := by
  have hh (k : Nat) (hk : k ≤ p+q) :
      (s.pos x y k).1 ≤ p ∧ (s.pos x y k).2 ≤ q := by
    induction k with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ k ih =>
      let a := s.pos x y k
      obtain ⟨hl,hr⟩ := ih (by omega)
      have hv : s.live a := decide_eq_true ⟨Nat.lt_of_le_of_lt hl hp,Nat.lt_of_le_of_lt hr hq⟩
      have hu : a.1+a.2 = k := live_pos hv
      rw [pos,advance,ite_eq_left hv]
      change a.1 ≤ p at hl
      change a.2 ≤ q at hr
      change (if s.edge x a.1 ≤ s.edge y a.2 then (a.1+1,a.2) else (a.1,a.2+1)).1 ≤ p ∧
        (if s.edge x a.1 ≤ s.edge y a.2 then (a.1+1,a.2) else (a.1,a.2+1)).2 ≤ q
      split
      · rename_i h
        by_cases hh : a.1 = p
        · have := prev_id hy hq hj (by omega : a.2 < q)
          have := top_id hx hp hi
          rw [hh] at h; omega
        exact ⟨by dsimp only; omega,hr⟩
      · rename_i h
        by_cases hh : a.2 = q
        · have := prev_id hx hp hi (by omega : a.1 < p)
          have := top_id hy hq hj
          rw [hh] at h; omega
        exact ⟨hl,by dsimp only; omega⟩
  obtain ⟨hl,hr⟩ := hh (p+q) (Nat.le_refl _)
  have hv : s.live (s.pos x y (p+q)) :=
    decide_eq_true ⟨Nat.lt_of_le_of_lt hl hp,Nat.lt_of_le_of_lt hr hq⟩
  have := live_pos hv
  exact ⟨by unfold span; omega,Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩

end Spec

end RangeMode.Cross
