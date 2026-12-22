module
public import Reach.ApexTrim

@[expose] public section

/-! All but possibly one branch lie in the same original component. Both forbidden graphs stay connected with diameter at most two after removing a vertex. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}

def Stable (F : Rel I) :=
  (∀ i, ¬F i i) ∧ (∀ i, ∃ j k, j ≠ k ∧ F i j ∧ F i k) ∧
    ∀ i j k, j ≠ i → k ≠ i → j = k ∨ F j k ∨ ∃ u, u ≠ i ∧ F j u ∧ F u k

theorem stable5 : Stable K5 := by unfold Stable K5; decide
set_option synthInstance.maxSize 8192 in
theorem stable33 : Stable K33 := by unfold Stable K33; decide

structure Star (H G : Rel V) (c : V → V) (h : V) : Prop where
  sym : both H
  old : ∀ x y, H x y → x ≠ h → y ≠ h → G x y ∧ c x = c y
  rod : ∀ x, H x h → c x = x

def set (c : V → V) (h t : V) : PredV V := fun x => x ≠ h ∧ c x = t

namespace Star
variable (w : Star H G c h)
include w

theorem petal (t) : Petal H G (set c h t) t := by
  refine ⟨w.sym,fun _ _ e x y => (w.old _ _ e x.1 y.1).1,?_⟩
  rintro x y e ⟨m,p⟩ n
  by_cases d : y=h
  · subst y; exact (w.rod _ e).symm.trans p
  exact False.elim (n ⟨d,(w.old _ _ e m d).2.symm.trans p⟩)

theorem same (g : connected H A) (m : ¬A h) (a : A x) (d : A y) : c x = c y := by
  have n : ∀ v, A v → v ≠ h := fun v t e => m (e ▸ t)
  suffices ∀ v, Within H A x v → c x = c v from this _ (g.2 _ _ a d)
  intro v p
  induction p with
  | nil => rfl
  | step _ e ih => exact ih.trans (w.old _ _ e.2.2 (n _ e.1) (n _ e.2.1)).2

theorem uniform (f : Stable F) (g : ∀ j, connected H (b j))
    (e : ∀ j k, F j k → Touch H (b j) (b k)) (m : ∀ j, j ≠ i → ¬ b j h)
    (d : j ≠ i) (n : k ≠ i) (a : b j x) (l : b k y) : c x = c y := by
  have adj {j k x y} (s : j ≠ i) (t : k ≠ i) (q : F j k) (u : b j x) (v : b k y) :
      c x = c y := by
    obtain ⟨p,r,l,z,h⟩ := e _ _ q
    exact (w.same (g j) (m j s) u l).trans
      (((w.old _ _ h (fun f => m j s (f ▸ l)) (fun f => m k t (f ▸ z))).2).trans
        (w.same (g k) (m k t) z v))
  rcases f.2.2 _ _ _ d n with rfl|p|⟨u,r,p,q⟩
  · exact w.same (g j) (m j d) a l
  · exact adj d n p a l
  obtain ⟨v,t⟩ := (g u).1
  exact (adj d r p a t).trans (adj r n q t l)

end Star

end Reach.Apex
