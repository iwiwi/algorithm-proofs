module
public import Reach.Families

@[expose] public section

/-! A vertex boundary counts incidences on both sides. Uncrossing applies also to hyperedges. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def touch (p : E → PredV V) (A : PredV E) (x : V) := ∃ e, A e ∧ p e x
def rim (p : E → PredV V) (J A : PredV E) := touch p A ⋒ touch p (J ⊟ A)
noncomputable def order (p : E → PredV V) (J A : PredV E) := size (rim p J A)

structure Side (J A : PredV E) : Prop where
  le : A ⊑ J
  inside : filled A
  outside : filled (J ⊟ A)

def joined (p : E → PredV V) (J : PredV E) (k : Nat) :=
  ∀ A, Side J A → k ≤ order p J A

structure Tight (p : E → PredV V) (J : PredV E) (k : Nat) (A : PredV E) : Prop
    extends Side J A where
  low : order p J A ≤ k

theorem Side.rev (h : Side J A) : Side J (J ⊟ A) :=
  ⟨drop _ _, h.outside,by rw [back h.le]; exact h.inside⟩

theorem rim_rev (h : A ⊑ J) : rim p J (J ⊟ A) = rim p J A := by
  rw [rim,back h,rim]; funext x; exact propext and_comm

theorem Tight.rev (h : Tight p J k A) : Tight p J k (J ⊟ A) :=
  ⟨h.toSide.rev,by rw [order,rim_rev h.le]; exact h.low⟩

theorem Tight.exact (h : Tight p J k A) (c : joined p J k) : order p J A = k :=
  Nat.le_antisymm h.low (c A h.toSide)

theorem touch_sub (u : A ⊑ B) : touch p A ⊑ touch p B :=
  fun _ ⟨e,a,t⟩ => ⟨e,u _ a,t⟩

theorem touch_join : touch p (A ⋓ B) = touch p A ⋓ touch p B := by
  funext x; apply propext
  constructor
  · rintro ⟨e,h,m⟩
    exact h.imp (fun a => ⟨_,a,m⟩) (fun b => ⟨_,b,m⟩)
  rintro (⟨e,a,m⟩|⟨e,b,m⟩)
  · exact ⟨_,.inl a,m⟩
  exact ⟨_,.inr b,m⟩

theorem touch_meet : touch p (A ⋒ B) ⊑ touch p A ⋒ touch p B := by
  rintro x ⟨e,⟨a,b⟩,m⟩
  exact ⟨⟨_,a,m⟩,⟨_,b,m⟩⟩

theorem complement_meet :
    J ⊟ A ⋓ J ⊟ B = J ⊟ (A ⋒ B) := by
  funext e; apply propext; unfold minus union meet; grind

theorem complement_join : (J ⊟ A) ⋒ (J ⊟ B) = J ⊟ (A ⋓ B) := by
  funext e; apply propext; unfold minus union meet; grind

variable [Listed V]

theorem add_order (p : E → PredV V) (u : A ⊑ J) :
    order p J A + size (touch p J) = size (touch p A) + size (touch p (J ⊟ A)) := by
  have t := inclusion (touch p A) (touch p (J ⊟ A))
  rwa [←touch_join,u.cover] at t

theorem measure_touch (p : E → PredV V) (A B : PredV E) :
    size (touch p (A ⋒ B)) + size (touch p (A ⋓ B)) ≤ size (touch p A) + size (touch p B) := by
  rw [touch_join,←inclusion (touch p A) (touch p B)]; exact Nat.add_le_add_right (touch_meet (p:=p) (A:=A) (B:=B)).size _

theorem uncross_bound (p : E → PredV V) (a : A ⊑ J) (b : B ⊑ J) :
    order p J (A ⋒ B) + order p J (A ⋓ B) ≤ order p J A + order p J B ∧
    (order p J A + order p J B ≤ order p J (A ⋒ B) + order p J (A ⋓ B) →
      touch p A ⋒ touch p B ⊑ touch p (A ⋒ B)) := by
  have c := add_order p a
  have d := add_order p b
  have u := add_order p ((meet_l A B).trans a)
  have v := add_order p (a.join b)
  have r := measure_touch p (J ⊟ A) (J ⊟ B)
  rw [complement_meet,complement_join] at r
  have h := measure_touch p A B
  refine ⟨by omega,fun t => ?_⟩
  have f := inclusion (touch p A) (touch p B)
  rw [←touch_join] at f
  have z : touch p (A ⋒ B) = touch p A ⋒ touch p B := touch_meet.equal (by omega)
  rw [z]; exact sub.refl _

end Reach.Sep
