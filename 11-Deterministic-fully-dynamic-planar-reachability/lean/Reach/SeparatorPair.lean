module
public import Reach.CornerRims

@[expose] public section

/-! Crossing order-two cuts are parallel on both poles or separate four distinct attachment sites. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem atom_size (e : E) : size (atom e) = 1 := by
  exact Lists.size_eq (l:=[e]) ⟨by simp,by simp [atom]⟩

theorem double_size [Listed E] {e f : E} (n : e ≠ f) : size (two e f) = 2 := by
  exact Lists.size_eq (l:=[e,f]) ⟨by simp [n],by simp [two]⟩

theorem atom_sub (h : A e) : atom e ⊑ A := by rintro i t; change i=e at t; rwa [t]
theorem two_sub {e f : E} (h : A e) (g : A f) : two e f ⊑ A := by
  rintro i (rfl|rfl) <;> assumption

theorem size_live [Listed E] (a : filled A) : 1 ≤ size A := by
  obtain ⟨e,h⟩ := a
  have t := (atom_sub h).size
  rwa [atom_size] at t

theorem nonzero [Listed E] (h : 1 ≤ size A) : filled A := by
  apply Classical.byContradiction; intro n
  have t : A = fun _ => False := by
    funext e; apply propext; exact iff_false_intro fun v => n ⟨e,v⟩
  rw [t,size_empty] at h; omega

theorem pair_set [Listed E] (u : size A = 2) : ∃ e f, e ≠ f ∧ A = two e f := by
  obtain ⟨e,h⟩ := nonzero (A:=A) (by omega)
  obtain ⟨f,m,n⟩ := (atom_sub h).diff (fun eq => by rw [←eq,atom_size] at u; contradiction)
  exact ⟨_,_,n,((two_sub m h).equal (by rw [u,double_size n]; exact Nat.le_refl _)).symm⟩

structure Opposed (p : E → PredV V) (J A B : PredV E) : Prop where
  points : ∃ x y, x ≠ y ∧ rim p J A = two x y ∧
    touch p B x ∧ ¬touch p (J ⊟ B) x ∧ touch p (J ⊟ B) y ∧ ¬touch p B y

variable [Listed V] (r : joined p J k) (a : Tight p J k A) (b : Tight p J k B)
    (cross : Cross J A B)
include r a b cross

theorem apart_ends (q : rim p J A ≠ rim p J B) (t : k ≤ 2) :
    k = 2 ∧ Opposed p J A B := by
  obtain ⟨y,u,v⟩ := find_outer r a b cross q
  obtain ⟨x,l,m⟩ := find_outer r a b.rev (cross.flip a.le b.le) (by rwa [rim_rev b.le])
  have h := (rim_split b.le l).resolve_right m
  have j := (rim_split b.le u).resolve_left v
  have n : x ≠ y := fun e => v (e ▸ h)
  have s := two_sub l u
  have w := s.size
  rw [double_size n] at w
  have z : size (rim p J A) = k := a.exact r
  have d : two x y = rim p J A := s.equal (by rw [double_size n]; omega)
  exact ⟨by omega,⟨_,_,n,d.symm,h,m,j,v⟩⟩

theorem cross_one (t : k = 1) : rim p J A = rim p J B :=
  Classical.byContradiction fun q => by have := (apart_ends r a b cross q (by omega)).1; omega

theorem cross_two (t : k = 2) :
    rim p J A = rim p J B ∨ (Opposed p J A B ∧ Opposed p J B A ∧
      apart (rim p J A) (rim p J B)) := by
  apply Classical.or_iff_not_imp_left.mpr; intro q
  have h := (apart_ends r a b cross q (by omega)).2
  refine ⟨h,(apart_ends r b a cross.sym (Ne.symm q) (by omega)).2,?_⟩
  obtain ⟨x,y,_,e,_,l,_,m⟩ := h.points
  rw [e]
  rintro z (rfl|rfl) u
  · exact l u.2
  exact m u.1

end Reach.Sep
