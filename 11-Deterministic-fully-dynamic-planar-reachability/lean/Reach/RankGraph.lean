module
public import Reach.ReducedShapes

@[expose] public section

/-! The ordinary support of a two-terminal incidence system. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

def span (p : E → PredV V) (J : PredV E) : Rel V :=
  fun x y => x ≠ y ∧ ∃ e, J e ∧ p e x ∧ p e y

def realPairs (p : E → PredV V) (J : PredV E) :=
  ∀ e, J e → ∃ a b, a ≠ b ∧ p e = two a b
def plenty (J : PredV E) := ∀ e, J e → filled (away J e)

theorem span_both (p : E → PredV V) (J : PredV E) : both (span p J) := by
  rintro x y ⟨n,e,h,u,v⟩
  exact ⟨n.symm,e,h,v,u⟩

theorem span_clean (p : E → PredV V) (J : PredV E) : clean (span p J) :=
  fun _ t => t.1 rfl

theorem span_mono (u : A ⊑ B) (a : span p A x y) : span p B x y := by
  obtain ⟨n,e,h,w⟩ := a
  exact ⟨n,_,u _ h,w⟩

theorem rank_pairs [Listed V] (r : joined p J 2) (t : bounded p J 2)
    (v : plenty J) : realPairs p J :=
  fun _ m => pair_set (atom_mass r t m (v _ m))

theorem realPairs.sub (r : realPairs p J) (a : A ⊑ J) : realPairs p A := fun _ h => r _ (a _ h)

theorem pair_at (t : realPairs p J) (u : J e) (h : p e x) :
    ∃ y, x ≠ y ∧ p e = two x y := by
  obtain ⟨a,b,n,w⟩ := t _ u
  rw [w] at h
  rcases h with rfl|rfl
  · exact ⟨_,n,w⟩
  exact ⟨_,n.symm,w.trans (funext (fun _ => propext or_comm))⟩

theorem span_live (a : endAt (span p J) x) : touch p J x := by
  obtain ⟨_,_,e,m,l,_⟩ := a
  exact ⟨_,m,l⟩

theorem touch_live (t : realPairs p J) (h : touch p J x) : endAt (span p J) x := by
  obtain ⟨e,m,v⟩ := h
  obtain ⟨y,n,w⟩ := pair_at t m v
  exact ⟨_,n,e,m,v,by rw [w]; exact .inr rfl⟩

theorem plenty_of (u : ¬parallel p J) : plenty J := by
  intro e m
  apply Classical.byContradiction; intro h
  have i : J ⊑ atom e := fun _ q => Classical.byContradiction fun n => h ⟨_,q,n⟩
  exact u (fun x y l k => congrArg p (Eq.trans (i x l) (Eq.symm (i y k))))

theorem many_of_pair [Listed E] {a b : E} (n : a ≠ b) (l : A a) (u : A b) :
    2 ≤ size A := by
  have h := (two_sub l u).size
  rwa [double_size n] at h

theorem another [Listed V] (r : joined p J k) (c : bounded p J k) (v : plenty J)
    (a : J e) (t : p e x) : ∃ f, J f ∧ p f x ∧ f ≠ e := by
  have h : rim p J (atom e) x := by rwa [atom_border r c a (v _ a)]
  obtain ⟨f,m,l⟩ := h.2
  exact ⟨_,m.1,l,m.2⟩

theorem local_many [Listed V] [Listed E] (r : joined p J k) (c : bounded p J k)
    (v : plenty J) (m : touch p J x) : 2 ≤ size (localEdges p J x) := by
  obtain ⟨e,a,t⟩ := m
  obtain ⟨f,h,l,n⟩ := another r c v a t
  exact many_of_pair n ⟨h,l⟩ ⟨a,t⟩

end Reach.Sep
