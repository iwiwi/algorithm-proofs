module

public import Diameter.Corner

@[expose] public section

/-!
# The opened rotation system

There is one new face for every boundary walk. All the old face
cycles, including their direction, are unchanged.
-/

namespace Diameter.Opening.Atlas

open Planar.QCircuit Planar.Target

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f : Nat} (a : Atlas u)

theorem fixed (S : G.Valid face) (e : Edge u) :
    region u face (a.model.next e) = region u face e := by
  cases e with
  | inl y => rw [a.next S,region,region,S.regions.fixed]
  | inr d => rw [a.prior,region,region,u.p.region.pre_same]

theorem faces (S : G.Valid face) : Orbits a.model.next (region u face) := by
  constructor
  · intro z
    cases z with
    | inl x =>
      obtain ⟨d,rfl⟩ := S.regions.full x
      exact ⟨.inl d,rfl⟩
    | inr x =>
      obtain ⟨d,rfl⟩ := u.p.G.regions.full x
      exact ⟨.inr d,rfl⟩
  intro x y
  refine ⟨fun eq => ?_,Along.invariant (a.fixed S)⟩
  cases x <;> cases y <;> simp only [region,Sum.inl.injEq,Sum.inr.injEq] at eq
  · exact Along.lift Sum.inl (fun d => by rw [←a.next S]; exact Along.single ..)
      ((S.regions.iff ..).mp eq)
  · contradiction
  · contradiction
  exact Along.lift Sum.inr (fun d => by rw [←a.prior]; exact Along.single ..)
    (((u.p.region.inv.reverse u.p.G.regions).iff ..).mp eq)

theorem star_fixed (S : G.Valid face) (e : Edge u) :
    a.vertex (a.turn e) = a.vertex e := by
  cases e with
  | inr d => exact congrArg id (a.after d)
  | inl y =>
    cases p : a.key y with
    | none => simpa only [turn,p,vertex] using a.spin S p
    | some d =>
      obtain rfl := (a.found ..).mp p
      simp [turn,a.direct,vertex,a.here,u.p.region.inv.right]

theorem skip_to {y z : Y} (q : Skip G.rot u.kept y z) :
    Along a.turn (.inl y) (.inl z) := by
  induction q with
  | hit => exact .refl
  | @pass y _ miss _ ih =>
    have step : a.turn (.inl y) = .inl (G.rot y) := by simp [turn,a.clear miss]
    exact (Along.single _ _).trans (step.symm ▸ ih)

theorem to_incidence (e : Edge u) :
    ∃ y, a.vertex e = a.slot y ∧ Along a.turn e (.inl y) := by
  cases e with
  | inl y => exact ⟨y,rfl,.refl⟩
  | inr d => exact ⟨_,(a.after d).symm,.more .refl⟩

theorem sweep (S : G.Valid face) {x y : Y} (h : a.slot x = a.slot y) :
    ∃ z, Along a.turn (.inl x) z ∧ Along a.turn (.inl y) z := by
  cases e : a.slot y with
  | inr d => exact ⟨_,a.skip_to ((a.loc _ _).mp (h.trans e)),a.skip_to ((a.loc _ _).mp e)⟩
  | inl z =>
    have p : G.vertex x = G.vertex y := by rw [←a.maps x,←a.maps y,h]
    have no : ¬u.inside (G.vertex x) := by rw [p,←a.maps y,e]; exact z.property
    let P t := G.vertex t = G.vertex x ∧ Along a.turn (.inl x) (.inl t)
    have step (t : Y) (b : P t) : P (G.rot t) := by
      have miss : ¬ u.kept t := by
        rintro ⟨d,rfl⟩
        exact no (b.1 ▸ u.belongs d)
      have g : a.turn (.inl t) = .inl (G.rot t) := by simp [turn,a.clear miss]
      exact ⟨(S.stars.fixed _).trans b.1,g ▸ b.2.more⟩
    have q := Along.transport P step ((S.stars.iff ..).mp p) ⟨rfl,.refl⟩
    exact ⟨_,q.2,.refl⟩

theorem stars (S : G.Valid face) (J : Index Y h) : Orbits a.turn a.vertex := by
  let I := J.sum u.p.G.darts
  have one (x y) (e : a.turn x = a.turn y) : x = y := by
    have inj := I.onto_inj (a.faces S).onto
    have d : a.reverse (a.reverse x) = x := a.dual S x
    have f : a.reverse (a.reverse y) = y := a.dual S y
    have b : a.model.next (a.reverse x) = a.model.next (a.reverse y) := by
      change a.turn (a.reverse _) = a.turn (a.reverse _)
      rw [d,f,e]
    exact d.symm.trans ((congrArg a.reverse (inj _ _ b)).trans f)
  constructor
  · intro v
    cases v with
    | inr e => exact ⟨.inl _,a.here e⟩
    | inl x =>
      obtain ⟨y,p⟩ := S.stars.full x.val
      have q : project u (a.slot y) = project u (.inl x) := (a.maps y).trans p
      exact ⟨.inl y,(node_unique x.property q.symm).symm⟩
  intro l r
  refine ⟨fun e => ?_,Along.invariant (a.star_fixed S)⟩
  obtain ⟨x,b,c⟩ := a.to_incidence l
  obtain ⟨y,d,f⟩ := a.to_incidence r
  obtain ⟨_,j,k⟩ := a.sweep S (b.symm.trans (e.trans d))
  exact (c.trans j).trans (I.reverse one (f.trans k))

theorem system (S : G.Valid face) (J : Index Y h) : Islands.System a.model (region u face) :=
  ⟨a.dual S,a.diff S,a.stars S J,a.faces S⟩

end Diameter.Opening.Atlas
