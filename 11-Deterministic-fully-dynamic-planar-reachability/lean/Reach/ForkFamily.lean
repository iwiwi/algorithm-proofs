module
public import Reach.BranchSort

@[expose] public section

/-! Normalization of free signs at tied minima. Nesting prevents one free edge and one constrained edge in the same minimum class. -/
namespace Reach.LR
variable {E B V X : Type} {h : E → Nat} {s : E → Bool}
  {A C : PredV E} {e f g u v : E}

structure Family (V B E : Type) where
  owner : B → V
  below : B → PredV E
  gate : V → Nat
  height : E → Nat
  nest : ∀ a c x y, owner a = owner c → a ≠ c → below a x → below c y →
    ∀ b, below b x → owner b ≠ owner a → below b y ∨
      ∀ d z, owner d = owner b → below d z → below a z

namespace Family

variable (F : Family V B E)
def rivals (a b : B) := F.owner a = F.owner b ∧ a ≠ b
def ret (a : B) (x : E) := F.below a x ∧ F.height x < F.gate (F.owner a)
def arms (v : V) (x : E) := ∃ a, F.owner a = v ∧ F.ret a x
def forced (x : E) := ∃ a b, F.rivals a b ∧ Dominates F.height (F.ret a) (F.ret b) x
def Admits (s : E → Bool) :=
  ∀ a b, F.rivals a b → PairRule F.height s (F.ret a) (F.ret b)

def Good (s : E → Bool) :=
  F.Admits s ∧ ∀ v, Pure F.height s (F.arms v)

noncomputable def normalize (s : E → Bool) (x : E) :=
  open Classical in if F.forced x then s x else true

variable {F} {a b : B} {w : V}

theorem rivals.symm (p : F.rivals a b) : F.rivals b a := ⟨p.1.symm,Ne.symm p.2⟩

theorem on_force (p : F.rivals a b) (h : Dominates F.height (F.ret a) (F.ret b) e) :
    F.normalize s e = s e :=
  ite_eq_left (show F.forced e from ⟨a,b,p,h⟩)

theorem Admits.normal (p : F.Admits s) : F.Admits (F.normalize s) := by
  intro a b z
  have r := p a b z
  refine ⟨?_,?_,?_⟩
  · intro e f u v
    rw [on_force z u,on_force z v]; exact r.first _ _ u v
  · intro e f u v
    rw [on_force z.symm u,on_force z.symm v]; exact r.second _ _ u v
  intro e f u v
  rw [on_force z u,on_force z.symm v]; exact r.different _ _ u v

theorem low_eq (p : Low h A e) (q : Low h A f) : h e = h f := by
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun t => p.2 ⟨_,q.1,t⟩))
    (Nat.le_of_not_gt (fun t => q.2 ⟨_,p.1,t⟩))

theorem same_force (p : F.Admits s) (i : Low F.height (F.arms w) e)
    (j : Low F.height (F.arms w) f) (k : F.forced e) : F.forced f ∧ s e = s f := by
  obtain ⟨a,b,z,he,g,hg,u⟩ := k
  obtain ⟨c,r,t⟩ := i.1
  obtain ⟨d,v,y⟩ := j.1
  have x := low_eq i j
  have distinct : F.owner c ≠ F.owner a := by
    intro eq
    exact i.2 ⟨g,⟨b,z.1.symm.trans (eq.symm.trans r),hg⟩,u⟩
  rcases F.nest a b _ _ z.1 z.2 he.1 hg.1 c t.1 distinct with m|m
  · exact False.elim (i.2 ⟨g,⟨c,r,m,Nat.lt_trans u t.2⟩,u⟩)
  have b₁ : Dominates F.height (F.ret a) (F.ret b) f :=
    ⟨⟨m d f (v.trans r.symm) y.1,x ▸ he.2⟩,g,hg,x ▸ u⟩
  exact ⟨⟨a,b,z,b₁⟩,(p a b z).first _ _ ⟨he,g,hg,u⟩ b₁⟩

theorem Admits.good (p : F.Admits s) : F.Good (F.normalize s) := by
  refine ⟨p.normal,?_⟩
  intro w e f i j
  by_cases h : F.forced e
  · obtain ⟨t,k⟩ := same_force p i j h
    simp [normalize,h,t,k]
  have t : ¬ F.forced f := fun u => h (same_force p j i u).1
  simp [normalize,h,t]

end Family

end Reach.LR
