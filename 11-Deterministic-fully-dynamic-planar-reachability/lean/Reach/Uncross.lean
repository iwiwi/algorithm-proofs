module
public import Reach.EdgeBorders

@[expose] public section

/-! Four nonempty corners of two crossing minimum separations are again minimum. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

structure Cross (J A B : PredV E) : Prop where
  base : filled (A ⋒ B)
  left : filled (A ⊟ B)
  right : filled (B ⊟ A)
  far : filled (J ⊟ (A ⋓ B))

theorem Cross.sym (h : Cross J A B) : Cross J B A := by
  refine ⟨?_,h.right,h.left,?_⟩
  · exact h.base.imp (fun _ t => t.symm)
  exact h.far.imp (fun _ t => ⟨t.1,fun q => t.2 q.symm⟩)

theorem Cross.flip (h : Cross J A B) (a : A ⊑ J) (b : B ⊑ J) :
    Cross J A (J ⊟ B) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact h.left.imp fun e m => ⟨m.1,a e m.1,m.2⟩
  · exact h.base.imp fun _ m => ⟨m.1,fun t => t.2 m.2⟩
  · exact h.far.imp fun _ m => ⟨⟨m.1,fun t => m.2 (.inr t)⟩,fun t => m.2 (.inl t)⟩
  obtain ⟨e,w,k⟩ := h.right
  exact ⟨e,b e w,fun t => t.elim k (fun l => l.2 w)⟩

theorem Cross.meet (h : Cross J A B) (a : A ⊑ J) : Side J (A ⋒ B) :=
  ⟨(meet_l _ _).trans a,h.base,h.left.imp (fun e t => ⟨a e t.1,fun m => t.2 m.2⟩)⟩

theorem Cross.union (h : Cross J A B) (a : A ⊑ J) (b : B ⊑ J) : Side J (A ⋓ B) :=
  ⟨a.join b,h.base.imp fun _ m => .inl m.1,h.far⟩

def strongSide (p : E → PredV V) (J : PredV E) (k : Nat) (A : PredV E) :=
  Tight p J k A ∧ ∀ B, Tight p J k B → ¬Cross J A B

variable [Listed V]

theorem uncross (r : joined p J k) (a : Tight p J k A) (b : Tight p J k B)
    (h : Cross J A B) :
    Tight p J k (A ⋒ B) ∧ Tight p J k (A ⋓ B) ∧ touch p A ⋒ touch p B ⊑ touch p (A ⋒ B) := by
  have l := h.meet a.le
  have u := h.union a.le b.le
  have c := r _ l
  have d := r _ u
  have i := a.exact r
  have j := b.exact r
  obtain ⟨z,w⟩ := uncross_bound p a.le b.le
  exact ⟨⟨l,by omega⟩,⟨u,by omega⟩,w (by omega)⟩

theorem uncross_side (r : joined p J k) (a : Tight p J k A) (b : Tight p J k B)
    (h : Cross J A B) :
    Tight p J k (A ⊟ B) ∧ touch p A ⋒ touch p (J ⊟ B) ⊑ touch p (A ⊟ B) := by
  have m : A ⋒ (J ⊟ B) = A ⊟ B := by
    funext e; apply propext; exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,a.le _ t.1,t.2⟩⟩
  rw [←m]
  obtain ⟨l,_,u⟩ := uncross r a b.rev (h.flip a.le b.le)
  exact ⟨l,u⟩

end Reach.Sep
