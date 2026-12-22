module
public import Reach.SeparatorPair

@[expose] public section

/-! Strong sides and the family of subpieces below them. A singleton always ends the recursion. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def Proper (A B : PredV E) := A ⊑ B ∧ A ≠ B
scoped infix:50 " ⊏ " => Reach.Sep.Proper

theorem Proper.le (u : A ⊏ B) : A ⊑ B := u.1
theorem Proper.ne (u : A ⊏ B) : A ≠ B := u.2
theorem Proper.left (u : A ⊏ B) (v : C ⊑ A) : C ⊏ B :=
  ⟨v.trans u.1,fun e => u.2 (u.1.anti (e ▸ v))⟩
theorem Proper.right (u : A ⊏ B) (v : B ⊑ C) : A ⊏ C :=
  ⟨u.1.trans v,fun e => u.2 (u.1.anti (e.symm ▸ v))⟩
theorem Proper.lt [Listed E] (u : A ⊏ B) : size A < size B := u.1.smaller (u.1.diff u.2)
theorem Proper.more (u : A ⊏ B) : filled (B ⊟ A) := u.1.diff u.2
theorem proper_of (u : A ⊑ B) (v : filled (B ⊟ A)) : A ⊏ B := by
  refine ⟨u,?_⟩
  obtain ⟨e,h,n⟩ := v
  exact fun q => n (q.symm ▸ h)

def Nested (A B : PredV E) := A ⊑ B ∨ B ⊑ A ∨ apart A B

theorem nested_of (a : A ⊑ D) (b : B ⊑ D) (out : filled (J ⊟ D))
    (n : ¬Cross J A B) : Nested A B := by
  by_cases i : A ⊑ B
  · exact .inl i
  by_cases j : B ⊑ A
  · exact .inr (.inl j)
  right; right; intro e h m
  have l : filled (A ⊟ B) := by
    apply Classical.byContradiction; intro q
    exact i (fun e v => Classical.byContradiction fun u => q ⟨e,v,u⟩)
  have r : filled (B ⊟ A) := by
    apply Classical.byContradiction; intro q
    exact j (fun e v => Classical.byContradiction fun u => q ⟨e,v,u⟩)
  exact n ⟨⟨_,h,m⟩,l,r,out.imp (fun f p => ⟨p.1,fun t => p.2 ((a.join b) f t)⟩)⟩

theorem atom_safe (J B : PredV E) (e) : ¬Cross J (atom e) B := by
  intro h
  obtain ⟨i,r,m⟩ := h.base
  obtain ⟨j,t,n⟩ := h.left
  exact n ((Eq.trans r (Eq.symm t)) ▸ m)

theorem strongSide.rev (s : strongSide p J k A) : strongSide p J k (J ⊟ A) := by
  refine ⟨s.1.rev,fun B q h => ?_⟩
  have z := (h.sym.flip q.le s.1.rev.le).sym
  rw [back s.1.le] at z
  exact s.2 B q z

theorem strongSide.nested (s : strongSide p J k A) (t : Tight p J k B)
    (a : A ⊑ D) (b : B ⊑ D) (out : filled (J ⊟ D)) : Nested A B :=
  nested_of a b out (s.2 _ t)

theorem lower_exists [Listed E] {P : PredV (PredV E)} {A : PredV E} (u : P A) :
    ∃ B, B ⊑ A ∧ P B ∧ ∀ C, C ⊏ B → ¬P C := by
  by_cases q : ∃ B, B ⊏ A ∧ P B
  · obtain ⟨B,l,r⟩ := q
    obtain ⟨D,s,t,h⟩ := lower_exists (A:=B) (P:=P) r
    exact ⟨D,s.trans l.le,t,h⟩
  exact ⟨A,sub.refl _,u,fun _ h k => q ⟨_,h,k⟩⟩
termination_by size A
decreasing_by exact l.lt

theorem upper_exists [Listed E] {P : PredV (PredV E)} {A : PredV E} (u : P A) :
    ∃ B, A ⊑ B ∧ P B ∧ ∀ C, B ⊏ C → ¬P C := by
  by_cases q : ∃ B, A ⊏ B ∧ P B
  · obtain ⟨B,l,r⟩ := q
    obtain ⟨D,s,t,h⟩ := upper_exists (A:=B) (P:=P) r
    exact ⟨D,l.le.trans s,t,h⟩
  exact ⟨A,sub.refl _,u,fun _ h k => q ⟨_,h,k⟩⟩
termination_by pop E - size A
decreasing_by
  have t := l.lt
  have z : size B ≤ pop E := by rw [←size_all]; exact size_mono (fun _ _ => trivial)
  omega

end Reach.Sep
