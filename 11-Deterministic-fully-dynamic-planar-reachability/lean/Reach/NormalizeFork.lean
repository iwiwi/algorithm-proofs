module
public import Reach.ForkFamily

@[expose] public section

/-! The normalized sign of a subtree minimum is used only when no lower sibling exists. Otherwise all returns of that subtree have the same sign. -/
namespace Reach.LR
variable {E B V X : Type} {h : E → Nat} {s : E → Bool}
  {A C : PredV E} {e f g u v : E}
namespace Family
variable {F : Family V B E} {a b c : B} {w : V}

theorem returns_in (r : F.ret a e) : F.arms (F.owner a) e := ⟨a,rfl,r⟩

theorem local_min (q : Low F.height (F.ret a) e) (h : ¬ Above F.height (F.arms (F.owner a)) e) :
    Low F.height (F.arms (F.owner a)) e := ⟨returns_in q.1,h⟩

theorem fixed_branch (p : F.Admits s) (q : Low F.height (F.ret a) e)
    (h : Above F.height (F.arms (F.owner a)) e) :
    ∀ x y, F.ret a x → F.ret a y → s x = s y := by
  obtain ⟨g,⟨d,v,u⟩,k⟩ := h
  have ne : a ≠ d := fun z => q.2 ⟨g,z.symm ▸ u,k⟩
  have big : ∀ j, F.ret a j → Dominates F.height (F.ret a) (F.ret d) j := by
    intro j t
    exact ⟨t,g,u,Nat.lt_of_lt_of_le k (Nat.le_of_not_gt (fun l => q.2 ⟨j,t,l⟩))⟩
  exact fun x y r w => (p a d ⟨v.symm,ne⟩).first _ _ (big x r) (big y w)

theorem Good.pure (p : F.Good s) (a : B) : Pure F.height s (F.ret a) := by
  intro x y i j
  by_cases h : Above F.height (F.arms (F.owner a)) x
  · exact fixed_branch p.1 i h x y i.1 j.1
  apply p.2 _ _ _ (local_min i h) (local_min j ?_)
  unfold Above at *; rwa [←low_eq i j]

theorem Good.comparable (p : F.Good s) (z : F.rivals a b) :
    ComparableMin F.height s (F.ret a) (F.ret b) := by
  by_cases l : ∃ x y, Low F.height (F.ret a) x ∧ Low F.height (F.ret b) y ∧
      F.height x = F.height y ∧ Above F.height (F.arms (F.owner a)) x
  · obtain ⟨x,y,h,k,u,v⟩ := l
    have e : Above F.height (F.arms (F.owner b)) y := by
      unfold Above at *; rw [←z.1,←u]; exact v
    exact .inr ⟨fixed_branch p.1 h v,fixed_branch p.1 k e⟩
  left
  intro x y hx hy m n eq
  have no : ¬ Above F.height (F.arms (F.owner a)) x := fun e =>
    l ⟨x,y,⟨hx,m⟩,⟨hy,n⟩,eq,e⟩
  have u : Low F.height (F.arms (F.owner a)) x := local_min ⟨hx,m⟩ no
  have v : Low F.height (F.arms (F.owner b)) y := local_min ⟨hy,n⟩ (by
    unfold Above at *; rw [←z.1,←eq]; exact no)
  rw [←z.1] at v
  exact p.2 _ _ _ u v

theorem Good.ordered {l t m w : E} (p : F.Good s) (z : F.rivals a b)
    (i : Extrema F.height (F.ret a) l t) (j : Extrema F.height (F.ret b) m w)
    (k : Le (key F.height s l t) (key F.height s m w)) (u : F.ret a e) (v : F.ret b f) :
    Comes F.height s e f :=
  sorted_returns i j (p.1 _ _ z) (p.comparable z) k u v

end Family

end Reach.LR
