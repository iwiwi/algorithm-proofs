module
public import Reach.CornerTips

@[expose] public section

/-! Compute endpoint incidence on the corners of a reduced skeleton. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def bounded (p : E → PredV V) (J : PredV E) (k : Nat) :=
  ∀ e, J e → size (p e) ≤ k
def localEdges (p : E → PredV V) (J : PredV E) (x : V) := fun e => J e ∧ p e x
def pairAt (p : E → PredV V) (J : PredV E) (x : V) := size (localEdges p J x) = 2

theorem touch_atom (p : E → PredV V) (e) : touch p (atom e) = p e := by
  funext x; apply propext
  refine ⟨?_,fun h => ⟨e,rfl,h⟩⟩
  rintro ⟨f,t,u⟩
  exact (show f=e from t) ▸ u

theorem atom_border [Listed V] (r : joined p J k) (c : bounded p J k) (m : J e)
    (o : filled (away J e)) : rim p J (atom e) = p e := by
  have t := r _ ⟨atom_sub m,⟨e,rfl⟩,o⟩
  apply sub.equal
  · intro x w
    have z := w.1
    rwa [touch_atom] at z
  exact Nat.le_trans (c e m) t

theorem atom_mass [Listed V] (r : joined p J k) (c : bounded p J k) (m : J e)
    (o : filled (away J e)) : size (p e) = k := by
  have u := r _ ⟨atom_sub m,⟨e,rfl⟩,o⟩
  rw [order,atom_border r c m o] at u
  exact Nat.le_antisymm (c e m) u

variable {f g : E} (s : Tips p J k e A B f g)
include s

theorem Tips.edge : J f := s.fst.le _ s.beside.1

theorem Tips.site (a : rim p J A x) (b : ¬touch p B x) :
    p e x ∧ p f x ∧ localEdges p J x = two f e := by
  have l : p f x := by
    rw [←touch_atom p f,←s.left]
    obtain ⟨z,h,t⟩ := a.1
    exact ⟨z,⟨h,fun w => b ⟨_,w,t⟩⟩,t⟩
  have h : p e x := by
    rw [←touch_atom p e,←s.far]
    obtain ⟨z,⟨u,v⟩,t⟩ := a.2
    exact ⟨z,⟨u,fun w => w.elim v (fun i => b ⟨_,i,t⟩)⟩,t⟩
  refine ⟨h,l,sub.anti ?_ (two_sub ⟨s.edge,l⟩ ⟨s.out.1,h⟩)⟩
  rintro z ⟨u,t⟩
  have n : ¬ B z := fun w => b ⟨_,w,t⟩
  by_cases m : A z
  · left; change atom f z; rw [←s.left]; exact ⟨m,n⟩
  right; change atom e z; rw [←s.far]; exact ⟨u,fun q => q.elim m n⟩

variable [Listed V] (r : joined p J k) (t : bounded p J k)
include r t

theorem Tips.same_ends (q : rim p J A = rim p J B) : p f = rim p J A := by
  symm; apply sub.equal
  · intro x a
    rw [←touch_atom p f,←s.left]
    exact (uncross_side r s.fst s.snd s.q).2 x ⟨a.1,(q ▸ a).2⟩
  exact Nat.le_trans (t f s.edge) (r _ s.fst.toSide)

theorem Tips.common (q : rim p J A = rim p J B) : p e = rim p J A := by
  symm; apply sub.equal
  · intro x a
    rw [←touch_atom p e,←s.far,←complement_join]
    have i := (s.q.flip s.fst.le s.snd.le).sym
    have j := (i.flip s.snd.rev.le s.fst.le).sym
    exact (uncross r s.fst.rev s.snd.rev j).2.2 x ⟨a.2,(q ▸ a).2⟩
  exact Nat.le_trans (t e s.out.1) (r _ s.fst.toSide)

end Reach.Sep
