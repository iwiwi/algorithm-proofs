module
public import Reach.QuotientRim

@[expose] public section

/-! A strong side of a quotient by strong sides lifts to a strong side of the starting system. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}
variable {L M N : PredV (PredV E)} (q : Partition J L)
include q

theorem Partition.split_part (u : M ⊑ L) (h : Cross J (expand M) B) (l : L A)
    (v : A e) (m : B e) (t : ¬ Cross J A B) : A ⊑ B := by
  intro f i
  apply Classical.byContradiction; intro n
  apply t
  refine ⟨⟨e,v,m⟩,⟨f,i,n⟩,?_,?_⟩
  · by_cases a : M A
    · obtain ⟨g,b,c⟩ := h.right
      exact ⟨g,b,fun d => c ⟨_,a,d⟩⟩
    obtain ⟨g,c,b⟩ := h.base
    exact ⟨g,b,fun d => a ((q.hits u l d).mp c)⟩
  by_cases a : M A
  · obtain ⟨g,j,w⟩ := h.far
    exact ⟨g,j,fun d => w (d.imp_left (expand_of a g))⟩
  obtain ⟨g,c,b⟩ := h.left
  exact ⟨g,q.under u _ c,fun d => d.elim (fun f => a ((q.hits u l f).mp c)) b⟩

structure StrongParts (p : E → PredV V) (J : PredV E) (k : Nat) (L : PredV (PredV E)) : Prop
    extends Partition J L where
  closed : ∀ A, L A → strongSide p J k A

omit q
variable (t : StrongParts p J k L)
include t

theorem StrongParts.saturated (u : M ⊑ L) (b : Tight p J k B) (h : Cross J (expand M) B) :
    expand (project L B) = B := by
  apply sub.anti
  · rintro e ⟨A,⟨_,l⟩,v⟩; exact l _ v
  intro e m
  obtain ⟨A,l,v⟩ := t.cover e (b.le _ m)
  exact ⟨A,⟨l,t.split_part u h l v m ((t.closed A l).2 _ b)⟩,v⟩

theorem StrongParts.transfer (s : strongSide (rim p J) L k M) :
    strongSide p J k (expand M) := by
  refine ⟨t.tight s.1,?_⟩
  intro B b h
  have z := t.saturated s.1.le b h
  have l : project L B ⊑ L := fun _ v => v.1
  exact s.2 _ (t.from_tight l (by rwa [z])) (t.cross s.1.le l (by rwa [z]))

theorem StrongParts.ceiling : bounded (rim p J) L k :=
  fun _ u => (t.closed _ u).1.low

end Reach.Sep
