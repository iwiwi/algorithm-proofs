module
public import Reach.RankGraph

@[expose] public section

/-! Transfer vertex cuts to edges. Every interior vertex has all its incidences on one side. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def starOf (p : E → PredV V) (J : PredV E) (U : PredV V) : PredV E :=
  fun e => J e ∧ ∃ x, U x ∧ p e x

variable {S U : PredV V} (h : Shore (span p J) S U)
include h

omit h in
theorem star_sup {x} (l : U x) : localEdges p J x ⊑ starOf p J U :=
  fun _ t => ⟨t.1,x,l,t.2⟩

theorem star_far {x} (l : other (span p J) S U x) : localEdges p J x ⊑ J ⊟ starOf p J U := by
  rintro e ⟨m,t⟩
  refine ⟨m,?_⟩
  rintro ⟨_,y,u,v⟩
  exact l.1.2 (h.exit _ _ u ⟨fun eq => l.2 (eq ▸ u),_,m,v,t⟩ l.2)

theorem star_side : Side J (starOf p J U) := by
  obtain ⟨x,u⟩ := h.populated
  obtain ⟨y,v⟩ := h.far
  obtain ⟨e,m,t⟩ := span_live (h.sub _ u).1
  obtain ⟨f,n,s⟩ := span_live v.1.1
  exact ⟨fun _ a => a.1,⟨e,m,x,u,t⟩,f,star_far h v _ ⟨n,s⟩⟩

theorem star_rim : rim p J (starOf p J U) ⊑ S := by
  rintro x ⟨⟨e,⟨m,⟨y,u,l⟩⟩,a⟩,⟨f,⟨n,v⟩,b⟩⟩
  have o : ¬U x := fun k => v ⟨n,x,k,b⟩
  exact h.exit _ _ u ⟨fun eq => o (eq ▸ u),e,m,l,a⟩ o

omit h in
theorem no_solo (l : 2 ≤ size A) : ¬solo A := by
  rintro ⟨e,rfl⟩; rw [atom_size] at l; omega

theorem star_proper [Listed V] [Listed E] (r : joined p J k) (c : bounded p J k)
    (v : plenty J) : properCut J (starOf p J U) := by
  obtain ⟨x,m⟩ := h.populated
  obtain ⟨y,n⟩ := h.far
  have l := local_many r c v (span_live (h.sub x m).1)
  have u := local_many r c v (span_live n.1.1)
  exact ⟨no_solo (Nat.le_trans l (star_sup m).size),no_solo (Nat.le_trans u (star_far h n).size)⟩

omit h in
theorem two_size_le [Listed V] (a b : V) : size (two a b) ≤ 2 := by
  by_cases t : a = b
  · subst b
    have e : two a a = atom a := by funext v; simp [atom,two]
    rw [e,atom_size]; decide
  exact Nat.le_of_eq (double_size t)

omit h in
theorem no_separation [Listed V] [Listed E] (r : joined p J 2) (c : bounded p J 2)
    (v : plenty J) (q : ¬complex p J 2) : strong (span p J) := by
  intro a b
  apply Classical.byContradiction; intro u
  obtain ⟨U,h,_⟩ := separated (span_both p J) u
  exact q ⟨_,⟨star_side h,Nat.le_trans (star_rim h).size (two_size_le a b)⟩,star_proper h r c v⟩

end Reach.Sep
