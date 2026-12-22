module
public import Reach.BankGrouping

@[expose] public section

/-! Any nonempty proper union of parallel arms has the constant interface. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {L M : PredV (PredV E)} {T : PredV V}

theorem rim_within (a : A ⊑ B) (b : B ⊑ J) : rim p J A ⊑ rim p B A ⋓ rim p J B := by
  rw [compose_rim a b]; exact (fun _ v => v.imp_right And.right)

theorem union_poles (h : Partition J L) (q : ∀ A, L A → rim p J A ⊑ T) (m : M ⊑ L) :
    rim p J (expand M) ⊑ T := by
  rw [←h.border p m]
  rintro x ⟨⟨B,v,i⟩,_⟩
  exact q _ (m _ v) x i

theorem band_poles (h : Partition J L) (q : ∀ A, L A → rim p J A ⊑ T)
    (a : L A) (b : L B) : rim p J (A ⋓ B) ⊑ T := by
  have s := union_poles h q (M:=atom A ⋓ atom B) ((atom_sub a).join (atom_sub b))
  rwa [expand_join,expand_atom,expand_atom] at s

theorem separate_pair (h : Partition J L) (m : L A) (q : L B) (e : E) (v : A e)
    (n : A ≠ B) : ¬B e := fun b => n (h.unique _ _ _ m q v b)

theorem touches_out (h : Partition J L) (a : L A) (b : L B) (c : L C)
    (l : C ≠ A) (r : C ≠ B) : filled (J ⊟ (A ⋓ B)) := by
  obtain ⟨e,m⟩ := h.each _ c
  exact ⟨_,h.le _ c _ m,fun t => t.elim (separate_pair h c a e m l) (separate_pair h c b e m r)⟩

theorem band_strict (h : Partition J L) (a : L A) (b : L B) (u : B ≠ A) : A ⊏ A ⋓ B := by
  obtain ⟨e,m⟩ := h.each _ b
  exact proper_of (fun _ g => .inl g) ⟨e,.inr m,separate_pair h b a e m u⟩

def tri (L : PredV E) := ∃ u v w, L u ∧ L v ∧ L w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w

theorem tri_at (h : tri J) (e : E) : ∃ f g, J f ∧ J g ∧ f ≠ g ∧ f ≠ e ∧ g ≠ e := by
  obtain ⟨a,b,c,u,v,w,l,m,n⟩ := h
  by_cases i : a=e
  · subst a; exact ⟨b,c,v,w,n,l.symm,m.symm⟩
  by_cases j : b=e
  · subst b; exact ⟨a,c,u,w,m,i,n.symm⟩
  exact ⟨a,b,u,v,l,i,j⟩

theorem two_or_three (u : filled J) (v : ¬solo J) : tri J ∨ ∃ a b, a ≠ b ∧ J = two a b := by
  obtain ⟨e,m⟩ := u
  obtain ⟨f,t,n⟩ := (atom_sub m).diff (fun q => v ⟨_,q.symm⟩)
  by_cases d : two f e = J
  · exact .inr ⟨_,_,n,d.symm⟩
  obtain ⟨g,w,r⟩ := (two_sub t m).diff d
  exact .inl ⟨g,f,e,w,t,m,fun k => r (.inl k),fun k => r (.inr k),n⟩

end Reach.Sep
