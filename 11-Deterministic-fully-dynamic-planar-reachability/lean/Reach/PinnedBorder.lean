module
public import Reach.TipEnds

@[expose] public section

/-! A real edge spanning a boundary fixes its poles in every crossing separation. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def containsPins (p : E → PredV V) (J A : PredV E) (e : E) :=
  J e ∧ rim p J A ⊑ p e

theorem pin_forces [Listed V] {k} (r : joined p J k) (a : Tight p J k A) (b : Tight p J k B)
    (u : Cross J A B) (l : containsPins p J A e) : rim p J B = rim p J A := by
  by_cases w : B e
  · exact all_inside r a b u (fun _ h => ⟨_,w,l.2 _ h⟩)
  have t := all_inside r a b.rev (u.flip a.le b.le) (fun _ h => ⟨e,⟨l.1,w⟩,l.2 _ h⟩)
  rwa [rim_rev b.le] at t

theorem rim_cap : rim p J (A ⋒ B) ⊑ rim p J A ⋓ rim p J B := by
  rintro x ⟨t,⟨e,⟨i,n⟩,l⟩⟩
  by_cases h : A e
  · exact .inr ⟨touch_sub (meet_r _ _) x t, e,⟨i,fun q => n ⟨h,q⟩⟩,l⟩
  exact .inl ⟨touch_sub (meet_l _ _) x t,e,⟨i,h⟩,l⟩

def insideOf (p : E → PredV V) (J : PredV E) (e : E) := fun f => J f ∧ p f ≠ p e

theorem smaller_pinned [Listed V] [Listed E] (r : joined p J k) (t : bounded p J k)
    (m : J e) (l : Side J A) (v : containsPins p J A e) :
    ∃ B, B ⊑ A ∧ strongSide p J k B ∧ rim p J B = p e := by
  let P := fun C => Side J C ∧ containsPins p J C e
  obtain ⟨B,i,⟨s,j⟩,u⟩ := lower_exists (P:=P) (A:=A) ⟨l,v⟩
  have b : Tight p J k B := ⟨s,Nat.le_trans j.2.size (t e m)⟩
  refine ⟨B,i,⟨b,?_⟩,j.2.equal (Nat.le_trans (t e m) (r B s))⟩
  intro C c h
  have same := pin_forces r b c h j
  have q := h.meet b.le
  have z : B ⋒ C ⊏ B := by
    apply proper_of (meet_l _ _)
    obtain ⟨f,a,n⟩ := h.left
    exact ⟨_,a,fun w => n w.2⟩
  exact u _ z ⟨q,m,rim_cap.trans (j.2.join (by rw [same]; exact j.2))⟩

theorem parallel_case [Listed V] [Listed E] (r : joined p J k)
    (t : bounded p J k) (i : irreducible p J k) {f} (m : J e) (u : J f) (n : e ≠ f)
    (q : p e = p f) : ∀ g, J g → p g = p e := by
  intro g h
  apply Classical.byContradiction; intro v
  let D := insideOf p J e
  have l : Side J D := ⟨fun _ a => a.1,⟨_,h,v⟩,e,m,fun a => a.2 rfl⟩
  have pin : containsPins p J D e := by
    refine ⟨m,?_⟩
    rintro x ⟨_,⟨a,⟨j,o⟩,b⟩⟩
    have eq : p a = p e := Classical.byContradiction fun d => o ⟨j,d⟩
    rwa [←eq]
  obtain ⟨B,s,j,a⟩ := smaller_pinned r t m l pin
  apply i _ j
  constructor
  · rintro ⟨w,rfl⟩
    have z := s w rfl
    exact z.2 ((atom_border r t z.1 j.1.outside).symm.trans a)
  rintro ⟨w,b⟩
  have x : (J ⊟ B) e := ⟨m,fun z => (s _ z).2 rfl⟩
  have y : (J ⊟ B) f := ⟨u,fun z => (s _ z).2 q.symm⟩
  rw [b] at x y
  exact n (Eq.trans x (Eq.symm y))

end Reach.Sep
