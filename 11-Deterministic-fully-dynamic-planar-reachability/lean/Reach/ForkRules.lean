module
public import Reach.ForkOther

@[expose] public section

/-! Ties are made precisely at global minima of the arms at one vertex. A conflicting pair is witnessed in both directions. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
namespace Layout
noncomputable section
variable (D : Layout F)

theorem tie_iff (a : B) (e : E) :
    tie (D.row a) (D.leaf e) ↔ F.ret a e ∧ Low F.height (F.arms (F.owner a)) e := by
  change (holds (D.arm a) (D.leaf e) ∧ ht (D.leaf e) = lo (D.localSpan a) ∧
    ht (D.leaf e) ≤ (D.row a).2) ↔ _
  rw [D.inside,D.height]
  constructor
  · rintro ⟨k,h,r⟩
    refine ⟨k,Family.returns_in k,?_⟩
    rintro ⟨f,⟨b,z,t⟩,w⟩
    have u := Nat.lt_of_le_of_lt (D.lower t) w
    by_cases p : a=b
    · subst b; omega
    exact Nat.not_lt_of_le r ((D.floor_iff (Nat.le_of_lt k.2)).mpr ⟨_,⟨z.symm,p⟩,u⟩)
  rintro ⟨k,_,m⟩
  refine ⟨k,Nat.le_antisymm ?_ (D.lower k),?_⟩
  · obtain ⟨l,t,r,g,_⟩ := D.extrema k
    rw [g]; exact Nat.le_of_not_gt (fun p => m ⟨_,Family.returns_in r.low,p⟩)
  apply Nat.le_of_not_gt
  intro u
  obtain ⟨b,r,t⟩ := (D.floor_iff (Nat.le_of_lt k.2)).mp u
  obtain ⟨_,f,x,y⟩ := (D.dominant r k).mp t
  exact m ⟨f,⟨b,r.1.symm,x⟩,y⟩

theorem crosses (r : F.rivals a b) :
    lo (D.localSpan b) < hi (D.localSpan a) ↔
      ∃ e, Dominates F.height (F.ret a) (F.ret b) e := by
  rw [D.high_gt]
  exact ⟨fun ⟨e,k,h⟩ => ⟨_,(D.dominant r k).mp h⟩,
    fun ⟨e,k⟩ => ⟨e,k.1,(D.dominant r k.1).mpr k⟩⟩

theorem conflict_iff (a b : B) :
    conflict (D.row a) (D.row b) ↔ F.rivals a b ∧
      (∃ e, Dominates F.height (F.ret a) (F.ret b) e) ∧
      ∃ f, Dominates F.height (F.ret b) (F.ret a) f := by
  change (rival (D.localSpan a) (D.localSpan b) ∧ lo (D.localSpan a) < hi (D.localSpan b) ∧
    lo (D.localSpan b) < hi (D.localSpan a)) ↔ _
  rw [D.rival_iff]
  exact and_congr_right fun h => by rw [D.crosses h,D.crosses h.symm,and_comm]

theorem peak_dom (k : Dominates F.height (F.ret a) (F.ret b) e) :
    ∃ t, Dominates F.height (F.ret a) (F.ret b) t ∧ focus (D.row a) = node (D.leaf t) := by
  obtain ⟨l,t,h,_,_,eq⟩ := D.extrema k.1
  obtain ⟨f,m,w⟩ := k.2
  exact ⟨t,⟨h.high,f,m,Nat.lt_of_lt_of_le w (h.limits _ k.1).2⟩,eq⟩

end
end Layout

end Reach.LR
