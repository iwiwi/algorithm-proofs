module
public import Reach.PinnedBorder

@[expose] public section

/-! A reduced rank-two skeleton with a nontrivial separation is a cycle or a parallel family. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def parallel (p : E → PredV V) (J : PredV E) := ∀ e f, J e → J f → p e = p f
def serial (p : E → PredV V) (J : PredV E) := ∀ x, touch p J x → pairAt p J x

variable [Listed V] [Listed E] {f g : E} (r : joined p J 2) (c : bounded p J 2)
    (i : irreducible p J 2) (n : ¬parallel p J)

include r c i n

theorem no_parallel {e f} (l : J e) (m : J f) (h : p e = p f) : e = f := by
  apply Classical.byContradiction; intro ne
  have p := parallel_case r c i l m ne h
  exact n (fun a b u v => (p _ u).trans (p _ v).symm)

theorem tip_degrees (s : Tips p J 2 e A B f g) : ∀ x, p e x → pairAt p J x := by
  have w := cross_two r s.fst s.snd s.q rfl
  rcases w with w|⟨⟨⟨x,y,_,e₁,_,_,_,a⟩⟩,⟨⟨u,v,_,e₂,_,_,_,b⟩⟩,t⟩
  · have eq := (s.same_ends r c w).trans (s.common r c w).symm
    exact (s.diff.1 (no_parallel r c i n s.edge s.out.1 eq)).elim
  have m : rim p J A y := by rw [e₁]; exact .inr rfl
  have l : rim p J B v := by rw [e₂]; exact .inr rfl
  obtain ⟨u,_,h⟩ := s.site m a
  obtain ⟨z,_,j⟩ := s.swap.site l b
  have diff : y ≠ v := fun e => t v (e ▸ m) l
  have cap := two_sub u z
  have eq := cap.equal (by rw [double_size diff]; exact c _ s.out.1)
  rw [←eq]
  rintro a (rfl|rfl)
  · exact (congrArg size h).trans (double_size s.diff.1)
  exact (congrArg size j).trans (double_size s.diff.2.1)

theorem in_series (q : complex p J 2) : serial p J := by
  rintro x ⟨e,m,h⟩
  obtain ⟨A,B,f,g,s⟩ := tips r i m q
  exact tip_degrees r c i n s x h

omit n in
theorem classified (q : complex p J 2) : parallel p J ∨ serial p J := by
  exact Classical.or_iff_not_imp_left.mpr (fun h => in_series r c i h q)

end Reach.Sep
