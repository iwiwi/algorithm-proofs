module
public import Reach.InheritedFrame

@[expose] public section

/-! A nonroot cut survives insertion exactly when the new edge avoids its interior. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {K : PredV E}

def middle (p : E → PredV V) (J A : PredV E) := touch p A ⊟ touch p (J ⊟ A)

structure Added (J K : PredV E) (e : E) : Prop where
  prev : J ⊑ K
  fresh : ¬J e
  here : K e
  only : ∀ f, K f → J f ∨ f = e

variable (g : Added J K e)
include g

theorem Added.full : K = J ⋓ atom e := sub.anti g.only (g.prev.join (atom_sub g.here))
theorem Added.drop : away K e = J := by
  apply sub.anti
  · rintro f ⟨m,n⟩
    exact (g.only _ m).resolve_right n
  exact root_cover g.prev g.fresh

theorem Added.more (u : A ⊑ J) : A ⊏ K := ⟨u.trans g.prev,
  fun l => g.fresh (u _ (l.symm ▸ g.here))⟩

theorem Added.form (p : E → PredV V) (u : A ⊑ J) :
    rim p K A = rim p J A ⋓ (middle p J A ⋒ p e) := by
  funext x; apply propext
  constructor
  · rintro ⟨a,h⟩
    by_cases z : touch p (J ⊟ A) x
    · exact .inl ⟨a,z⟩
    obtain ⟨f,⟨m,n⟩,t⟩ := h
    rcases g.only f m with i|rfl
    · exact (z ⟨f,⟨i,n⟩,t⟩).elim
    exact .inr ⟨⟨a,z⟩,t⟩
  rintro (⟨a,⟨f,⟨m,n⟩,t⟩⟩|⟨⟨a,_⟩,t⟩)
  · exact ⟨a,f,⟨g.prev _ m,n⟩,t⟩
  exact ⟨a,e,⟨g.here,fun h => g.fresh (u _ h)⟩,t⟩

theorem Added.grow (p : E → PredV V) (u : A ⊑ J) : rim p J A ⊑ rim p K A := by
  rw [g.form p u]; exact fun _ h => .inl h

theorem Added.origin [Listed V] (h : Tight p K k A) (l : A ⊏ J) : Tight p J k A :=
  ⟨⟨l.le,h.inside,l.more⟩,Nat.le_trans (g.grow p l.le).size h.low⟩

theorem Added.retains [Listed V] (r : joined p J k) (a : Tight p J k A) :
    Tight p K k A ↔ apart (middle p J A) (p e) := by
  constructor
  · intro v
    have eq := (g.grow p a.le).equal (Nat.le_trans v.low (r A a.toSide))
    intro x m h
    have z : rim p K A x := by rw [g.form p a.le]; exact .inr ⟨m,h⟩
    rw [←eq] at z; exact m.2 z.2
  intro n
  refine ⟨⟨a.le.trans g.prev,a.inside,(g.more a.le).more⟩,?_⟩
  apply Nat.le_trans _ a.low
  apply size_mono
  rw [g.form p a.le]
  exact fun _ w => w.resolve_right (fun t => n _ t.1 t.2)

theorem Added.frame [Listed V] (r : joined p J k) (s : joined p K k)
    (l : A ⊏ J) (h : Tight p K k A) : Frame p J K k A := by
  have a := g.origin h l
  exact ⟨a,h,(g.grow p l.le).equal (Nat.le_trans h.low (r A a.toSide)),r,s⟩

theorem Added.buried [Listed V] (r : joined p J k) (s : joined p K k)
    (u : B ⊏ A) (v : A ⊏ J) (h : Tight p K k A) :
    strongSide p J k B ↔ strongSide p K k B := (g.frame r s v h).persists u

end Reach.Sep
