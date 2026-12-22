module
public import Reach.RailStage

@[expose] public section

/-! Restricting connected branch sets to a component joined to a temporary hub by a single edge. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}

structure Petal (H G : Rel V) (P : PredV V) (t : V) : Prop where
  sym : both H
  old : ∀ x y, H x y → P x → P y → G x y
  unique : ∀ x y, H x y → P x → ¬ P y → x = t

def cut (A P : PredV V) := fun x => A x ∧ P x
namespace Petal
variable (w : Petal H G P t)
include w

theorem trim (p : Within H A x y) (s : A x) (u : P x) :
    ∃ z, A z ∧ P z ∧ Within G (cut A P) x z ∧
      (P y → z = y) ∧ (¬ P y → z = t) := by
  induction p with
  | nil => exact ⟨x,s,u,.nil,fun _ => rfl,fun e => (e u).elim⟩
  | @step a y p e ih =>
    obtain ⟨z,g,f,l,m,n⟩ := ih
    by_cases r : P y
    · refine ⟨y,e.2.1,r,?_,fun _ => rfl,fun k => (k r).elim⟩
      by_cases b : P a
      · rw [m b] at l
        exact l.step ⟨⟨e.1,b⟩,⟨e.2.1,r⟩,w.old _ _ e.2.2 b r⟩
      exact (show z=y from (n b).trans (w.unique y a (w.sym e.2.2) r b).symm) ▸ l
    refine ⟨z,g,f,l,fun e => (r e).elim,fun _ => ?_⟩
    by_cases b : P a
    · exact (m b).trans (w.unique _ _ e.2.2 b r)
    exact n b

theorem connected_cut (g : connected H A) (u : ∃ x, cut A P x) : connected G (cut A P) := by
  refine ⟨u,?_⟩
  rintro x y ⟨a,b⟩ ⟨d,e⟩
  obtain ⟨_,_,_,p,h,_⟩ := w.trim (g.2 _ _ a d) a b
  exact h e ▸ p

theorem must (g : connected H A) (u : ∃ x, cut A P x) (a : A y) (e : ¬P y) : A t := by
  obtain ⟨x,s,b⟩ := u
  obtain ⟨z,f,_,_,_,r⟩ := w.trim (g.2 _ _ s a) s b
  exact r e ▸ f

theorem touches (g : connected H A) (l : connected H B)
    (u : ∃ x, cut A P x) (v : ∃ x, cut B P x) (d : ∀ x, A x → B x → False)
    (a : Touch H A B) : Touch G (cut A P) (cut B P) := by
  obtain ⟨x,y,m,n,e⟩ := a
  by_cases b : P x
  · by_cases r : P y
    · exact ⟨x,y,⟨m,b⟩,⟨n,r⟩,w.old _ _ e b r⟩
    exact False.elim (d _ (w.unique _ _ e b r ▸ m) (w.must l v n r))
  have f := w.must g u m b
  by_cases r : P y
  · exact False.elim (d _ f (w.unique _ _ (w.sym e) r b ▸ n))
  exact False.elim (d _ f (w.must l v n r))
end Petal

end Reach.Apex
