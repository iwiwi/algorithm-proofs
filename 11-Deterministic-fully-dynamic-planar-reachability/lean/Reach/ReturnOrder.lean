module
public import Reach.Core

@[expose] public section

/-! Return constraints at one vertex of a depth-first tree. The sign true designates the side before the subtree in the contour. -/
namespace Reach.LR
variable {E B V X : Type} {h : E → Nat} {s : E → Bool}
  {A C : PredV E} {e f g u v : E}

def Dominates (h : E → Nat) (A C : PredV E) (e : E) :=
  A e ∧ ∃ f, C f ∧ h f < h e

def Above (h : E → Nat) (A : PredV E) (e : E) := ∃ f, A f ∧ h f < h e

def Low (h : E → Nat) (A : PredV E) (e : E) := A e ∧ ¬Above h A e

def Pure (h : E → Nat) (s : E → Bool) (A : PredV E) :=
  ∀ e f, Low h A e → Low h A f → s e = s f

def Aligned (h : E → Nat) (s : E → Bool) (A C : PredV E) :=
  ∀ e f, Dominates h A C e → Dominates h A C f → s e = s f

def Opposite (h : E → Nat) (s : E → Bool) (A C : PredV E) :=
  ∀ e f, Dominates h A C e → Dominates h C A f → s e ≠ s f

structure PairRule (h : E → Nat) (s : E → Bool) (A C : PredV E) : Prop where
  first : Aligned h s A C
  second : Aligned h s C A
  different : Opposite h s A C

def Request (h : E → Nat) (s : E → Bool) (A C : PredV E) (left : Bool) :=
  (∀ e, Dominates h A C e → s e = left) ∧
  (∀ e, Dominates h C A e → s e = !left)

theorem Request.rule {l : Bool} (t : Request h s A C l) : PairRule h s A C := by
  refine ⟨fun e f u v => (t.1 _ u).trans (t.1 _ v).symm,
    fun e f u v => (t.2 _ u).trans (t.2 _ v).symm,?_⟩
  intro e f a b
  rw [t.1 e a,t.2 f b]
  cases l <;> decide

theorem PairRule.swap (p : PairRule h s A C) : PairRule h s C A :=
  ⟨p.second,p.first,fun _ _ a b => Ne.symm (p.different _ _ b a)⟩

def Common (h : E → Nat) (s : E → Bool) (A C : PredV E) :=
  ∀ e f, A e → C f → (¬Above h A e) → (¬Above h C f) → h e = h f → s e = s f

def Comes (h : E → Nat) (s : E → Bool) (e f : E) :=
  (s e = true ∨ s f = false) ∧
    (s e = true → s f = true → h f ≤ h e) ∧
    (s e = false → s f = false → h e ≤ h f)

theorem comes_refl (h : E → Nat) (s : E → Bool) (e : E) : Comes h s e e := by
  unfold Comes; cases s e <;> simp

theorem comes_trans (a : Comes h s e f) (b : Comes h s f g) : Comes h s e g := by
  unfold Comes at *; grind

structure Extrema (h : E → Nat) (A : PredV E) (x y : E) : Prop where
  low : A x
  high : A y
  limits : ∀ e, A e → h x ≤ h e ∧ h e ≤ h y

theorem Extrema.minimal {l t : E} (q : Extrema h A l t) : Low h A l :=
  ⟨q.low,fun ⟨e,k,u⟩ => Nat.not_lt_of_le (q.limits e k).1 u⟩

theorem Extrema.uniform {l t : E} (q : Extrema h A l t)
    (a : Aligned h s A C) (m : C f) (w : h f < h l) (u : A e) :
    s e = s t :=
  a _ _ ⟨u,f,m,Nat.lt_of_lt_of_le w (q.limits _ u).1⟩
    ⟨q.high,f,m,Nat.lt_of_lt_of_le w (q.limits _ q.high).1⟩

end Reach.LR
