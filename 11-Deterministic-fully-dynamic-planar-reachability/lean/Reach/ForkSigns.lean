module
public import Reach.ForkWires

@[expose] public section

/-! Equivalence between realizable signs and satisfiable sparse constraints. The program does not receive a witness. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
namespace Layout
noncomputable section
variable (D : Layout F)

def extend (s : E → Bool) (x : Nat) : Bool := by
  classical
  exact decide ((∃ e, node (D.leaf e) = x ∧ s e = true) ∨
    ∃ a e, hub (D.row a) = x ∧ Low F.height (F.arms (F.owner a)) e ∧ s e = true)

theorem distinct_nodes (a : B) (e : E) : node (D.leaf e) ≠ hub (D.row a) :=
  fun k => Nat.zero_ne_one (pair_inj k).1

theorem extend_leaf (s : E → Bool) (e : E) :
    D.extend s (node (D.leaf e)) = s e := by
  apply Bool.eq_iff_iff.mpr
  simp only [extend,decide_eq_true_eq]
  constructor
  · rintro (⟨f,h,d⟩|⟨a,f,h,_⟩)
    · rwa [←(D.id_eq ..).mp h]
    exact False.elim (D.distinct_nodes _ _ h.symm)
  exact fun k => .inl ⟨_,rfl,k⟩

theorem extend_hub (g : F.Good s) (h : Low F.height (F.arms (F.owner a)) e) :
    D.extend s (hub (D.row a)) = s e := by
  apply Bool.eq_iff_iff.mpr
  simp only [extend,decide_eq_true_eq]
  constructor
  · rintro (⟨f,k,_⟩|⟨b,f,k,u,q⟩)
    · exact False.elim (D.distinct_nodes _ _ k)
    have m := (D.groups b a).mp (pair_inj k).2
    rw [m] at u
    exact (g.2 _ _ _ h u).trans q
  exact fun k => .inr ⟨_,_,rfl,h,k⟩

def system (z : Nat → Bool) :=
  Hub.Sat (equal (rows D.bs D.es) D.es) (opposite (rows D.bs D.es)) z

theorem feasible (g : F.Good s) : D.system (D.extend s) := by
  constructor
  · intro x y m
    rcases D.equal_iff.mp m with ⟨a,e,rfl,rfl,b,z,k⟩|⟨a,e,rfl,rfl,_,k⟩
    · obtain ⟨t,u,r⟩ := D.peak_dom k
      rw [r,D.extend_leaf,D.extend_leaf]
      exact (g.1 _ _ z).first _ _ u k
    rw [D.extend_hub g k,D.extend_leaf]
  intro x y m
  obtain ⟨a,b,rfl,rfl,z,⟨e,h⟩,f,k⟩ := D.opposite_iff.mp m
  obtain ⟨t,u,r⟩ := D.peak_dom h
  obtain ⟨v,w,p⟩ := D.peak_dom k
  rw [r,p,D.extend_leaf,D.extend_leaf]
  exact (g.1 _ _ z).different _ _ u w

def restrict (z : Nat → Bool) (e : E) := z (node (D.leaf e))

variable {D} {z : Nat → Bool}

theorem agreed (g : D.system z) (r : F.rivals a b)
    (k : Dominates F.height (F.ret a) (F.ret b) e) :
    D.restrict z e = z (focus (D.row a)) :=
  (g.1 _ _ (D.equal_iff.mpr (.inl ⟨a,e,rfl,rfl,b,r,k⟩))).symm

theorem aligned (g : D.system z) (r : F.rivals a b) :
    Aligned F.height (D.restrict z) (F.ret a) (F.ret b) :=
  fun _ _ h k => (agreed g r h).trans (agreed g r k).symm

theorem min_agreed (g : D.system z) (k : Low F.height (F.arms (F.owner a)) e) :
    D.restrict z e = z (hub (D.row a)) := by
  obtain ⟨b,h,r⟩ := k.1
  have d : hub (D.row a) = hub (D.row b) :=
    congrArg (pair 1) ((D.groups ..).mpr h.symm)
  rw [d]
  exact (g.1 _ _ (D.equal_iff.mpr (.inr ⟨b,e,rfl,rfl,r,h.symm ▸ k⟩))).symm

theorem valid (g : D.system z) : F.Good (D.restrict z) := by
  constructor
  · intro a b r
    refine ⟨aligned g r,aligned g r.symm,?_⟩
    intro e f h k
    rw [agreed g r h,agreed g r.symm k]
    exact g.2 _ _ (D.opposite_iff.mpr ⟨a,b,rfl,rfl,r,⟨_,h⟩,_,k⟩)
  intro v e f h k
  obtain ⟨a,rfl,_⟩ := h.1
  rw [min_agreed g h,min_agreed g k]

end
end Layout

end Reach.LR
