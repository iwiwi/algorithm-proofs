module

public import Diameter.Rotation.QRegion

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout.Region
open Planar.Target Ray

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  (R : A.Region face)

theorem at_entry (d) : R.node (R.entry d) = .inl (A.vertex d) := by
  unfold entry
  split <;> rfl

theorem spin (d) : Along R.turn (R.entry d) (edge d) := by
  unfold entry
  split
  · exact .more .refl
  · exact .refl

theorem spin_edges (d e) (eq : A.vertex d = A.vertex e) : Along R.turn (edge d) (edge e) :=
  Along.lift edge (fun x => (Along.single R.turn (edge x)).trans (R.spin _))
    ((R.ok.stars.iff _ _).mp eq)

theorem spin_to (d) (p : R.Port) (eq : A.vertex d = A.vertex p.val) :
    Along R.turn (edge d) (up p) := by
  obtain ⟨v,hv⟩ := R.ok.stars.onto p.val
  have h : A.vertex d = A.vertex v := eq.trans
    ((congrArg A.vertex hv).symm.trans (R.ok.stars.fixed _))
  have t : R.turn (edge v) = up p := by
    rw [turn,hv,entry,dite_eq_left p.property]
  exact t ▸ Along.more (R.spin_edges _ _ h)

theorem spin_hub (p q : R.Port) (eq : R.mouth p = R.mouth q) :
    Along R.turn (down p) (down q) := by
  have t : Along R.pre p.val q.val :=
    ((R.inv.reverse R.ok.regions).iff _ _).mp (congrArg Subtype.val eq)
  have path : ∀ d, Along R.pre p.val d → ∀ h : R.port d,
      Along R.turn (down p) (down ⟨d,h⟩) := by
    intro d l
    induction l with
    | refl => intro; exact .refl
    | more e ih =>
      intro h
      exact .more (ih ((R.back _).mp h))
  exact path _ t q.property

theorem stars : Orbits R.turn R.node := by
  have step : ∀ d, R.node (R.turn d) = R.node d := by
    intro d
    cases d with
    | edge d => rw [turn,R.at_entry,R.ok.stars.fixed]; rfl
    | up => rfl
    | down p => exact congrArg Sum.inr (R.prior p)
  refine ⟨?_,fun x y => ⟨?_,Along.invariant step⟩⟩
  · rintro (v|⟨w,h⟩)
    · obtain ⟨d,rfl⟩ := R.ok.stars.full v
      exact ⟨edge d,rfl⟩
    · obtain ⟨d,rfl⟩ := R.ok.regions.full w
      exact ⟨down ⟨d,h⟩,rfl⟩
  · intro eq
    cases x <;> cases y <;> simp only [node,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at eq <;>
      try contradiction
    · exact R.spin_edges _ _ eq
    · exact R.spin_to _ _ eq
    · exact (Along.single R.turn _).trans (R.spin_edges _ _ eq)
    · exact (Along.single R.turn _).trans (R.spin_to _ _ eq)
    · exact R.spin_hub _ _ eq

theorem tri : R.fan.Tri := by
  intro x
  cases x with
  | edge d =>
    by_cases h : R.port d
    · have k := R.next_port ⟨d,h⟩
      rw [k]
      change edge (R.earlier (R.later ⟨d,h⟩)).val = edge d
      rw [R.before]
    · have t := mt (R.forward _).mp h
      rw [R.next_free d h,R.next_free _ t,R.next_free _ (mt (R.forward _).mp t),R.natural d h]
  | up p =>
    change R.fan.next (edge (R.earlier p).val) = up p
    rw [R.next_port,R.after]
  | down p =>
    change R.fan.next (R.fan.next (edge p.val)) = down p
    rw [R.next_port]
    change down (R.earlier (R.later p)) = down p
    rw [R.before]

theorem fixed (x) : R.tile (R.fan.next x) = R.tile x := by
  cases x with
  | edge d =>
    by_cases h : R.port d
    · rw [R.next_port ⟨d,h⟩,tile,tile,R.before,base,dite_eq_left h]
    · rw [R.next_free _ h,tile,tile,R.base_adj _ h]
  | up => rfl
  | down p => exact R.edge_tile p

theorem follow_edges {d e} (h : R.base d = R.base e) : Along R.fan.next (edge d) (edge e) := by
  by_cases v : R.port d
  · have t : d = e := by
      unfold base at h
      rw [dite_eq_left v] at h
      split at h
      · exact congrArg Subtype.val (Sum.inr.inj h)
      · contradiction
    rw [t]
    exact .refl
  · have eq : face d = face e := by
      unfold base at h
      rw [dite_eq_right v] at h
      split at h
      · contradiction
      · exact congrArg Subtype.val (Sum.inl.inj h)
    have t : Along R.fan.next (edge d) (edge (A.next d)) := by
      rw [←R.next_free _ v]; exact .more .refl
    have choices : e = d ∨ e = A.next d ∨ e = A.next (A.next d) := by
      let L z := z = d ∨ z = A.next d ∨ z = A.next (A.next d)
      have step : ∀ z, L z → L (A.next z) := by
        rintro z (rfl|rfl|rfl)
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · exact .inl (R.natural _ v)
      exact Along.transport L step ((R.ok.regions.iff _ _).mp eq) (.inl rfl)
    rcases choices with rfl|rfl|rfl
    · exact .refl
    · exact t
    · rw [←R.next_free _ (mt (R.forward _).mp v)]
      exact .more t


def anchor : R.Ray → D
  | edge d => d
  | down p => p.val
  | up p => (R.earlier p).val

theorem back_anchor (x : R.Ray) : Along R.fan.next x (edge (R.anchor x)) := by
  cases x with
  | edge => exact .refl
  | up => exact .more (.more .refl)
  | down => exact .more .refl

theorem to_ray (x : R.Ray) : Along R.fan.next (edge (R.anchor x)) x := by
  cases x with
  | edge => exact .refl
  | up p =>
    have h := Along.single R.fan.next (edge (R.earlier p).val)
    rw [R.next_port,R.after] at h
    exact h
  | down p =>
    have h := Along.single R.fan.next (edge p.val)
    rw [R.next_port] at h
    have u : R.fan.next (up (R.later p)) = down p := congrArg down (R.before p)
    have t := Along.more h
    rw [u] at t
    exact t

theorem base_anchor (x : R.Ray) : R.base (R.anchor x) = R.tile x :=
  ((R.back_anchor x).invariant R.fixed).symm

theorem faces : Orbits R.fan.next R.tile := by
  refine ⟨?_,fun x y => ⟨fun e => ?_,Along.invariant R.fixed⟩⟩
  · intro p
    obtain ⟨d,a⟩ := R.face_tile p
    exact ⟨edge d,a⟩
  · exact (R.back_anchor x).trans ((R.follow_edges
      ((R.base_anchor x).trans (e.trans (R.base_anchor y).symm))).trans (R.to_ray y))

theorem linked : R.fan.Linked := by
  intro P step x y
  let L := fun v => P (.inl v)
  have hit (u v) : L u → L v := R.ok.link L (fun d => step (edge d)) u v
  have enter : ∀ i, P i → ∃ v, L v := by
    rintro (v|⟨f,h⟩) p
    · exact ⟨v,p⟩
    · obtain ⟨d,rfl⟩ := R.ok.regions.full f
      exact ⟨_,step (down ⟨d,h⟩) p⟩
  intro a
  obtain ⟨v,m⟩ := enter _ a
  rcases y with v'|⟨f,h⟩
  · exact hit v v' m
  · obtain ⟨d,rfl⟩ := R.ok.regions.full f
    exact step (up ⟨d,h⟩) (hit v _ m)

theorem valid : R.fan.Valid R.tile where
  dual x := by cases x <;> simp [fan,reverse,R.ok.dual]
  different x := by cases x <;> simp [fan,reverse,R.ok.different]
  stars := R.stars
  regions := R.faces
  link := R.linked

theorem no_loop : R.fan.Loopless := by
  intro x
  cases x with
  | edge d => exact fun e => R.loopless d (Sum.inl.inj e)
  | up => exact fun h => by cases h
  | down => exact fun h => by cases h

noncomputable def starSphere (G : A.Sphere face n h f) :
    R.fan.Sphere R.tile (n+G.faces.count R.hole)
      (h+(G.darts.count R.port+G.darts.count R.port))
      (G.faces.count (Neg R.hole)+G.darts.count R.port) :=
  ⟨R.valid,R.vertices G,R.rays G,R.tiles G,by
    have card : G.faces.count R.hole + G.faces.count (Neg R.hole) = f := by
      have t := G.faces.split_mass (fun _ => 1) R.hole
      rw [Index.weight,Credit.total_const,Nat.one_mul,G.faces.length] at t
      exact t
    have := G.euler
    omega⟩

end Planar.QCircuit.Layout.Region
