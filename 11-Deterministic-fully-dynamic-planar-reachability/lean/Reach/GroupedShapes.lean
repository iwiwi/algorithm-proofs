module
public import Reach.SeriesEnds

@[expose] public section

/-! When a union of whole arms becomes a child, its quotient retains the type of the old node. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {K : PredV E} {L : PredV (PredV E)} [Listed E] [Listed V]
variable (f : Frame p J K 2 A) (q : Node p J 2 L) (c : Across L A)
include f q c

omit [Listed E] in
theorem new_hub : hub p K 2 A = atom (K ⊟ A) ⋓ project L A := by
  rw [hub,←f.same_children (sub.refl A), c.children q]

omit [Listed E] in
theorem packed_rim (t : parallel (rim p J) L) (h : hub p K 2 A B) :
    rim p K B = rim p J A := by
  rw [new_hub f q c] at h
  rcases h with h|⟨l,o⟩
  · rw [show B=K ⊟ A from h,rim_rev f.new.le,←f.same]
  rw [←f.border o]
  obtain ⟨M,m,rfl,_⟩ := c
  exact (union_eq f.before q.toStrongParts t l m).symm

omit [Listed E] in
theorem packed_parallel (t : parallel (rim p J) L) :
    parallel (rim p K) (hub p K 2 A) :=
  fun _ _ a b => (packed_rim f q c t a).trans (packed_rim f q c t b).symm

omit [Listed E] in
theorem arm_at (t : touch (rim p K) (hub p K 2 A) x) :
    ∃ B, project L A B ∧ rim p J B x := by
  obtain ⟨B,h,u⟩ := t
  rw [new_hub f q c] at h
  rcases h with i|i
  · rw [show B=K ⊟ A from i,rim_rev f.new.le,←f.same] at u
    obtain ⟨e,m,y⟩ := u.1
    obtain ⟨D,l,d⟩ := q.cover _ (f.old.le _ m)
    exact ⟨D,⟨l,c.covered q.toPartition l m d⟩,⟨_,d,y⟩,
      touch_sub (between (c.covered q.toPartition l m d)) _ u.2⟩
  exact ⟨B,i,f.border i.2 ▸ u⟩

theorem pack_inside (t : serial (rim p J) L)
    (a : project L A B) (m : project L A C) (n : B ≠ C)
    (u : rim p J B x) (v : rim p J C x) :
    localEdges (rim p K) (hub p K 2 A) x ⊑ two B C := by
  rintro D ⟨l,h⟩
  rw [new_hub f q c] at l
  rcases l with l|l
  · rw [show D=K ⊟ A from l,rim_rev f.new.le,←f.same] at h
    obtain ⟨e,⟨i,z⟩,w⟩ := h.2
    exact (z ((a.2.join m.2) _ (series_star q t a.1 m.1 n u v _ ⟨i,w⟩))).elim
  exact series_two t a.1 m.1 n u v l.1 (f.border l.2 ▸ h)

theorem pack_end (t : serial (rim p J) L)
    (a : project L A B) (m : L C) (n : B ≠ C) (u : rim p J B x) (v : rim p J C x)
    (o : ¬C ⊑ A) : localEdges (rim p K) (hub p K 2 A) x ⊑ two B (K ⊟ A) := by
  rintro D ⟨l,h⟩
  rw [new_hub f q c] at l
  rcases l with l|l
  · exact .inr l
  rcases series_two t a.1 m n u v l.1 (f.border l.2 ▸ h) with w|w
  · exact .inl w
  exact (o (w ▸ l.2)).elim

theorem packed_series (t : serial (rim p J) L) (j : Node p K 2 (hub p K 2 A)) :
    serial (rim p K) (hub p K 2 A) := by
  intro x m
  have lower := local_many (j.joined f.after) j.ceiling j.room_each m
  obtain ⟨B,b,h⟩ := arm_at f q c m
  obtain ⟨C,l,n,u⟩ := q.pin b.1 h
  apply Nat.le_antisymm _ lower
  by_cases v : C ⊑ A
  · exact Nat.le_trans (pack_inside f q c t b ⟨l,v⟩ n.symm h u).size (two_size_le _ _)
  exact Nat.le_trans (pack_end f q c t b l n.symm h u v).size (two_size_le _ _)

end Reach.Sep
