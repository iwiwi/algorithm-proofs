module
public import Reach.HomeLoop

@[expose] public section

/-! Lossless fixed-stride arrays of bounded natural words. No alphabet-size estimate substitutes for injectivity. -/
namespace Reach.Packed
open Wagner
variable {X Y Z : Type} {b k l h : Nat} {P : PredV X} {Q : PredV Y}

def equalFor (k : Nat) (u v : Nat → Nat) := ∀ i, i < k → u i = v i

def Fits (b k : Nat) (P : PredV X) :=
  ∃ f : X → Nat → Nat, (∀ x, P x → ∀ i, i < k → f x i < b) ∧
    ∀ x y, P x → P y → equalFor k (f x) (f y) → x=y

theorem Fits.pull (m : Fits b k Q) (g : X → Y)
    (into : ∀ x, P x → Q (g x)) (inj : ∀ x y, P x → P y → g x = g y → x=y) : Fits b k P := by
  obtain ⟨f,h,j⟩ := m
  exact ⟨fun x => f (g x),fun x a => h _ (into _ a),
    fun x y a c e => inj _ _ a c (j _ _ (into _ a) (into _ c) e)⟩

theorem Fits.rel (m : Fits b k Q) (R : X → Y → Prop)
    (into : ∀ x, P x → ∃ y, Q y ∧ R x y)
    (inj : ∀ x y z, P x → P y → R x z → R y z → x=y) : Fits b k P := by
  classical
  obtain ⟨f,h,j⟩ := m
  let g := fun x => if e : P x then f (Classical.choose (into x e)) else fun _ => 0
  refine ⟨g,?_,?_⟩
  · intro x t
    unfold g
    rw [dite_eq_left t]
    exact h _ (Classical.choose_spec (into x t)).1
  intro x y s t e
  simp only [g,dite_eq_left s,dite_eq_left t] at e
  have l := Classical.choose_spec (into x s)
  have r := Classical.choose_spec (into y t)
  have eq := j _ _ l.1 r.1 e
  exact inj _ _ _ s t (eq ▸ l.2) r.2

theorem Fits.sub {P' : PredV X} (m : Fits b k P) (s : ∀ x, P' x → P x) : Fits b k P' :=
  m.pull id s (fun _ _ _ _ e => e)

theorem Fits.pad (m : Fits b k P) (p : 0 < b) (e : k ≤ l) : Fits b l P := by
  obtain ⟨f,h,j⟩ := m
  refine ⟨fun x i => if i<k then f x i else 0,?_,?_⟩
  · intro x t i _; dsimp only; split
    · exact h _ t _ ‹_›
    exact p
  intro x y s t a
  apply j _ _ s t
  intro i u
  simpa only [ite_eq_left u] using a i (Nat.lt_of_lt_of_le u e)

theorem Fits.pair (m : Fits b k P) (w : Fits b l Q) :
    Fits b (k+l) (fun z : X × Y => P z.1 ∧ Q z.2) := by
  obtain ⟨f,h,j⟩ := m
  obtain ⟨g,s,t⟩ := w
  refine ⟨fun z i => if i<k then f z.1 i else g z.2 (i-k),?_,?_⟩
  · intro z a i r; dsimp only; split
    · exact h _ a.1 _ ‹_›
    exact s _ a.2 _ (by omega)
  intro x y u v a
  apply Prod.ext
  · apply j _ _ u.1 v.1; intro i r
    simpa only [ite_eq_left r] using a i (by omega)
  apply t _ _ u.2 v.2; intro i r
  simpa only [ite_eq_right (show ¬k+i < k by omega),Nat.add_sub_cancel_left] using a (k+i) (by omega)

theorem word (f : X → Nat) (h : ∀ x, P x → f x < b)
    (i : ∀ x y, P x → P y → f x=f y → x=y) : Fits b 1 P :=
  ⟨fun x _ => f x,fun x a _ _ => h _ a,fun x y m n t => i x y m n (t 0 (by decide))⟩

theorem natWord (b : Nat) : Fits b 1 (fun x => x < b) :=
  word id (fun _ u => u) (fun _ _ _ _ h => h)

theorem finiteWord (h : k ≤ b) : Fits b 1 (fun _ : Fin k => True) :=
  word Fin.val (fun x _ => Nat.lt_of_lt_of_le x.isLt h) (fun _ _ _ _ t => Fin.ext t)

end Reach.Packed
