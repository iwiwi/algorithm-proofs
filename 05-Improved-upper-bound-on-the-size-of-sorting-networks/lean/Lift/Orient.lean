module

public import Lift.Tail

/-! # Reflection and normalization of the price grids -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Strip

variable {p d : Rat} {T : Family} {w : Units} {h : History}
  {A B C : Plane} {R : Nat} {u : QReal}

def flip (A : Plane) : Plane := ⟨A.a,A.b,A.g,A.r,A.l⟩
def flat (a : QReal) : Plane := ⟨a,0,0,0,0⟩

theorem twice (h : History) : h.reflect.reflect=h := by cases h <;> rfl
theorem back (h : History) : h.reflect.upper=h.lower.reflect := by
  rw [History.upper,twice]

theorem pos_flip (ha : A.positive) : (flip A).positive :=
  ⟨ha.1,ha.2.1,ha.2.2.2,ha.2.2.1⟩

/-- A row in the physical orientation. Both orientations are included
at the midpoint. The constant child has just the zero row. -/
inductive Facing (T : Family) : History → Rat → Plane → Prop
  | constant {h : History} {p : Rat} (hc : p=0 ∨ p=1) : Facing T h p (flat 0)
  | direct {h : History} {p : Rat} {A : Plane} (hp : 0<p) (hq : p≤1/2) (ha : T h p A) : Facing T h p A
  | reverse {h : History} {p : Rat} {A : Plane} (hp : 0<1-p) (hq : 1-p≤1/2) (ha : T h.reflect (1-p) A) :
      Facing T h p (flip A)

theorem mirror (ha : Facing T h p A) : Facing T h.reflect (1-p) (flip A) := by
  cases ha with
  | constant hc => exact .constant (by grind)
  | direct hp hq ha =>
    apply Facing.reverse (by grind) (by grind)
    rwa [twice,show 1-(1-p)=p by grind]
  | reverse hp hq ha => exact .direct hp hq ha

/-- Only convex combinations are needed at this point. -/
inductive Mixture (T : Family) (h : History) (p : Rat) : Plane → Prop
  | one {A : Plane} (ha : Facing T h p A) : Mixture T h p A
  | mix {A B : Plane} {v : QReal} (hv : 0 ≤ v) (hv' : v ≤ 1)
      (ha : Mixture T h p A) (hb : Mixture T h p B) : Mixture T h p (A.blend B v)

/-- P scales the intercept. D scales the remaining coordinates, with
an extra factor of ln 2 on the price of the split. -/
def convert (w : Units) (p : Rat) (A : Plane) : Plane :=
  ⟨w.P (light p)*A.a,w.D (light p)*A.b,w.D (light p)*(ln 2*A.g),
    w.D (light p)*A.l,w.D (light p)*A.r⟩

def physical (w : Units) (T : Family) : Family :=
  fun h p B => ∃ A, Facing T h p A ∧ B=convert w p A

theorem convert_flat (w : Units) (p : Rat) (a : QReal) :
    convert w p (flat a)=flat (w.P (light p)*a) := by
  unfold convert flat
  congr 1 <;> grind

theorem convert_flip (w : Units) (p : Rat) (A : Plane) :
    convert w (1-p) (flip A) = flip (convert w p A) := by
  unfold flip convert
  rw [fold_mirror]

theorem physical_flip (ha : physical w T h p A) : physical w T h.reflect (1-p) (flip A) := by
  obtain ⟨B,hB,rfl⟩ := ha
  exact ⟨_,mirror hB,(convert_flip _ _ _).symm⟩

theorem lift_mix (w : Units) (ha : Mixture T h p A) :
    Hull (physical w T) h p (convert w p A) := by
  induction ha with
  | one ha => exact .single ⟨_,ha,rfl⟩
  | @mix A B v hv hv' _ _ ia ib =>
    have he : convert w p (A.blend B v)=(convert w p A).blend (convert w p B) v := by
      unfold convert Plane.blend
      congr 1 <;> grind
    rw [he]; exact .mix hv hv' ia ib

theorem hull_flip (ha : Hull (physical w T) h p A) :
    Hull (physical w T) h.reflect (1-p) (flip A) := by
  induction ha with
  | single ha => exact .single (physical_flip ha)
  | mix hv hv' _ _ ia ib => exact .mix hv hv' ia ib
  | @cap A _ hn ih =>
    have he : flip (A.cap p)=(flip A).cap (1-p) := by
      unfold flip Plane.cap
      rw [fold_mirror];congr 1 <;> grind
    rw [he]
    exact .cap ih (pos_flip hn)

theorem mirror_pay (R : Nat) (p d : Rat) : reserve R (1-p) d = reserve R p d := by
  rw [reserve,reserve,HRat_symm,IRat_symm,show 1-(1-p)=p by grind,
    show 2-d/p-d/(1-p)=2-d/(1-p)-d/p by grind]

theorem transition_flip (ht : Transition R h p d A B C u) :
    Transition R h.reflect (1-p) d (flip A) (flip C) (flip B) u := by
  obtain ⟨hu,hl,hr,hv⟩ := ht
  unfold Transition
  rw [twice,show 1-(1-p)=p by grind,mirror_pay,IRat_symm]
  refine ⟨hu,hr,hl,?_⟩
  simp only [flip];grind

def Covered (R : Nat) (w : Units) (T : Family) (h : History) (p d : Rat) (A : Plane) :=
  ∃ B C u, Hull (physical w T) h.lower (p-d) B ∧ Hull (physical w T) h.upper (p+d) C ∧
    Transition R h p d A B C u

theorem covered_flip (hc : Covered R w T h p d A) :
    Covered R w T h.reflect (1-p) d (flip A) := by
  obtain ⟨B,C,u,hb,hc,ht⟩ := hc
  refine ⟨flip C,flip B,u,?_,?_,transition_flip ht⟩
  · have := hull_flip hc
    rwa [History.upper,twice,show 1-(p+d)=1-p-d by grind] at this
  · rw [back,show 1-p+d=1-(p-d) by grind]
    exact hull_flip hb

end Strip

end VariableTree.Analysis
