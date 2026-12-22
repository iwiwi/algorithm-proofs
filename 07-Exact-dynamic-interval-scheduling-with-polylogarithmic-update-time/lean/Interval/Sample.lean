module

public import Interval.Grid

@[expose] public section

namespace Interval.Fast
open Page (mid)
namespace Grid

def extract (t : Grid) : Nat → Nat → Nat → Nat → Nat → Entry
  | 0, a, _, p, q => if p ≤ a ∧ a ≤ q then t.edge else none
  | d+1, a, b, p, q =>
    if q < a ∨ b < p then none
    else if p ≤ a ∧ b ≤ q then t.sample
    else pick (extract t.left d a (mid a b) p q)
      (extract t.right d (mid a b+1) b p q)

/-- In a clipped range a nonempty summary is an actual entry. An empty
summary proves absence of marks. -/
def Sampled (t : Grid) (d a b p q : Nat) : Entry → Prop
  | none => ∀ x, a ≤ x → x ≤ b → p ≤ x → x ≤ q → t.look d a b x = none
  | some y => ∃ x, a ≤ x ∧ x ≤ b ∧ p ≤ x ∧ x ≤ q ∧ t.look d a b x = some y

variable {d a b p q : Nat} {t : Grid} {u v : Entry}

theorem Sampled.combine (ab : a < b)
    (l : Sampled t.left d a (mid a b) p q u)
    (r : Sampled t.right d (mid a b+1) b p q v) :
    Sampled t (d+1) a b p q (pick u v) := by
  have halves := Page.halves ab
  cases u with
  | some y =>
    obtain ⟨x, ax, xm, px, xq, eq⟩ := l
    exact ⟨x, ax, by omega, px, xq, by rw [look, ite_eq_left xm]; exact eq⟩
  | none =>
    cases v with
    | some y =>
      obtain ⟨x, mx, xb, px, xq, eq⟩ := r
      exact ⟨x, by omega, xb, px, xq, by rw [look, ite_eq_right (by omega)]; exact eq⟩
    | none =>
      intro x ax xb px xq
      rw [look]
      split
      next xm => exact l x ax xm px xq
      next xm => exact r x (by omega) xb px xq

theorem sampled_all (st : t.shape d a b) (ab : a ≤ b) (size : b < a + 2^d)
    (pa : p ≤ a) (bq : b ≤ q) : Sampled t d a b p q t.sample := by
  induction d generalizing t a b with
  | zero =>
    change t.sample = t.edge at st
    rw [st]
    cases e : t.edge with
    | some => exact ⟨a, Nat.le_refl _, ab, pa, by omega, e⟩
    | none => exact fun _ _ _ _ _ => e
  | succ d ih =>
    by_cases eq : a = b
    · obtain ⟨e, rfl⟩ := st.2.2.1 eq
      cases e with
      | none => exact fun _ _ _ _ _ => look_flat ..
      | some y => exact ⟨a, Nat.le_refl _, ab, pa, by omega, look_flat ..⟩
    have hm := Page.halves (show a < b by omega)
    have sz := Page.half_size size
    rw [st.1]
    exact Sampled.combine (by omega)
      (ih st.2.2.2.1 hm.1 sz.1 pa (by omega))
      (ih st.2.2.2.2 hm.2 sz.2 (by omega) bq)

theorem sampled_extract (p q : Nat) (st : t.shape d a b) (ab : a ≤ b)
    (size : b < a + 2^d) : Sampled t d a b p q (t.extract d a b p q) := by
  induction d generalizing t a b with
  | zero =>
    have eq : b = a := by simp at size; omega
    rw [extract]
    split
    next inside =>
      cases e : t.edge with
      | some => exact ⟨a, Nat.le_refl _, ab, inside.1, inside.2, e⟩
      | none => exact fun _ _ _ _ _ => e
    · intro x ax xb px xq; omega
  | succ d ih =>
    rw [extract]
    split
    · intro x ax xb px xq; omega
    split
    next cover => exact sampled_all st ab size cover.1 cover.2
    have hm := Page.halves (show a < b by omega)
    have sz := Page.half_size size
    exact Sampled.combine (by omega)
      (ih st.2.2.2.1 hm.1 sz.1)
      (ih st.2.2.2.2 hm.2 sz.2)

end Grid

structure Marks (d B : Nat) (p : Pool) (f : Fresh) (A : List Nat) (t : Grid) : Prop where
  well : t.shape d 0 B
  atPoint : ∀ x, x ≤ B → Label p f (imageOf p A) x (t.look d 0 B x)

variable {d B : Nat} {p : Pool} {f : Fresh} {A : List Nat} {t : Grid}

theorem Marks.empty (d B : Nat) (no : batchOf f p = []) :
    Marks d B p f [] (.flat none) := by
  refine ⟨Grid.flat_shape .., ?_⟩
  intro x xb
  rw [Grid.look_flat]
  exact (Overlay.empty B no).atPoint x xb

theorem Marks.found {a b : Nat} {y : Out} (m : Marks d B p f A t) (w : B < 2^d)
    (e : t.extract d 0 B a b = some y) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ y = scan p x ∧ 0 < y.count ∧ y.last ∈ imageOf p A := by
  have fact := Grid.sampled_extract a b m.well (Nat.zero_le _) (by simpa using w)
  rw [e] at fact
  obtain ⟨x, _, xb, ax, xl, eq⟩ := fact
  have h := m.atPoint x xb
  rw [eq] at h
  exact ⟨x, ax, xl, h⟩

theorem Marks.miss {a b x : Nat} (m : Marks d B p f A t) (w : B < 2^d)
    (e : t.extract d 0 B a b = none) (ax : a ≤ x) (xb : x ≤ b) (bound : x ≤ B) :
    Clean p f x := by
  have fact := Grid.sampled_extract a b m.well (Nat.zero_le _) (by simpa using w)
  rw [e] at fact
  have h := m.atPoint x bound
  rw [fact x (Nat.zero_le _) bound ax xb] at h
  exact h

end Interval.Fast
