module
public import Reach.SeriesContact

@[expose] public section

/-! The union of an arm on each side crosses the shared separator of adjacent nodes. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem border_union : rim p J (A ⋓ B) ⊑ rim p J A ⋓ rim p J B := by
  rintro x ⟨a,⟨e,⟨m,n⟩,u⟩⟩
  rw [touch_join] at a
  rcases a with a|a
  · exact .inl ⟨a,e,⟨m,fun h => n (.inl h)⟩,u⟩
  exact .inr ⟨a,e,⟨m,fun h => n (.inr h)⟩,u⟩

theorem joined_pair (v : B ⊏ J ⊟ A) (w : C ⊏ A)
    (l : filled B) (r : filled C) : Cross J A (B ⋓ C) := by
  refine ⟨r.imp (fun _ a => ⟨w.le _ a,.inr a⟩),?_,
    l.imp (fun _ b => ⟨.inl b,(v.le _ b).2⟩),?_⟩
  · exact w.more.imp (fun _ t => ⟨t.1,fun h => h.elim (fun g => (v.le _ g).2 t.1) t.2⟩)
  exact v.more.imp (fun _ t => ⟨t.1.1,fun h => h.elim t.1.2
    (fun d => d.elim t.2 (fun j => t.1.2 (w.le _ j)))⟩)

variable {L M : PredV (PredV E)} (q : Node p J 2 L) (s : Node p J 2 M)
    (a : L A) (v : M (J ⊟ A))
include q s a v

theorem neighbor_band (b : L B) (n : B ≠ A) (c : M C) (m : C ≠ J ⊟ A) :
    2 < order p J (B ⋓ C) := by
  have w := s.room v c m
  rw [back (q.le _ a)] at w
  have h := joined_pair (q.room a b n) w (q.each _ b) (s.each _ c)
  apply Nat.lt_of_not_ge
  intro t
  have f : Side J (B ⋓ C) :=
    ⟨(q.le _ b).join (s.le _ c),(q.each _ b).imp (fun _ g => .inl g),
      h.far.imp (fun _ y => ⟨y.1,fun g => y.2 (.inr g)⟩)⟩
  exact (q.closed _ a).2 _ ⟨f,t⟩ h

omit q s a v in
theorem other_arm {A : PredV E} {L : PredV (PredV E)} (l : Node p J k L) (b : L A) :
    ∃ B, L B ∧ B ≠ A := l.room_each A b |>.imp (fun _ t => t)

theorem no_double_parallel [Listed V] (l : parallel (rim p J) L) (u : parallel (rim p J) M) :
    False := by
  obtain ⟨B,b,n⟩ := other_arm q a
  obtain ⟨C,c,m⟩ := other_arm s v
  have t := neighbor_band q s a v b n c m
  have y : rim p J (B ⋓ C) ⊑ rim p J A := by
    refine sub.trans (border_union (p:=p) (J:=J) (A:=B) (B:=C)) ?_
    rw [l _ _ b a,u _ _ c v,rim_rev (q.le _ a)]
    exact (sub.refl _).join (sub.refl _)
  exact Nat.not_le_of_lt t (Nat.le_trans y.size (q.closed _ a).1.low)

end Reach.Sep
