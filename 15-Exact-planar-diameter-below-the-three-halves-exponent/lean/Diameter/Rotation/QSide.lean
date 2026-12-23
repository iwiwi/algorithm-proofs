module

public import Diameter.Rotation.QFan

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout.Region
open Planar.Target Ray

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  (R : A.Region face) {P : R.Tile → Prop}

def owns (P : R.Tile → Prop) (d : D) := P (R.base d)

def keep (P : R.Tile → Prop) (d : D) := R.owns P d ∨ R.owns P (A.rev d)

theorem symmetric (P : R.Tile → Prop) : A.Sym (R.keep P) := by
  intro d
  rw [keep,keep,R.ok.dual,or_comm]

noncomputable def witness (t : R.Tile) := (R.face_tile t).choose

theorem pick_tile (t : R.Tile) : R.base (R.witness t) = t := (R.face_tile t).choose_spec

theorem some_side (w : (R.fan.mirror R.tile).Bond P) : ∃ d, R.keep P d := by
  obtain ⟨d,h⟩ := w.hit
  have p : ∃ v, P v := by
    apply Classical.byContradiction
    intro none
    exact h (propext ⟨fun u => False.elim (none ⟨_,u⟩),fun u => False.elim (none ⟨_,u⟩)⟩)
  obtain ⟨v,hit⟩ := p
  exact ⟨R.witness v,.inl (by rwa [owns,R.pick_tile])⟩

theorem original {d e} (eq : R.base d = R.base e) :
    d = e ∨ ¬R.port d ∧ face d = face e := by
  unfold base at eq
  split at eq <;> split at eq
  · exact .inl (congrArg Subtype.val (Sum.inr.inj eq))
  · contradiction
  · contradiction
  · exact .inr ⟨by assumption,congrArg Subtype.val (Sum.inl.inj eq)⟩

theorem unchanged {d e} (eq : face d = face e) (h : ¬R.port d) : R.base d = R.base e := by
  have h' : ¬R.port e := by unfold port at *; rwa [←eq]
  rw [base,base,dite_eq_right h,dite_eq_right h']
  exact congrArg Sum.inl (Subtype.ext eq)

theorem common {C : V → Prop}
    (flat : ∀ d, R.keep P d → C (A.vertex d) = C (A.End d))
    {d e} (eq : R.base d = R.base e) (p : R.owns P d) :
    C (A.vertex d) = C (A.vertex e) := by
  rcases R.original eq with rfl|⟨free,same⟩
  · rfl
  · let L u := face u = face d ∧ C (A.vertex d) = C (A.vertex u)
    have step : ∀ u, L u → L (A.next u) := by
      rintro u ⟨t,h⟩
      have keep : R.keep P u := .inl (by rw [owns,←R.unchanged t.symm free]; exact p)
      exact ⟨(R.ok.regions.fixed _).trans t,
        h.trans ((flat _ keep).trans (congrArg C (next_vertex R.ok _)).symm)⟩
    exact (Along.transport L step ((R.ok.regions.iff _ _).mp same) ⟨rfl,rfl⟩).2

theorem within {C : V → Prop}
    (flat : ∀ d, R.keep P d → C (A.vertex d) = C (A.End d))
    (v : R.Ray) (p : P (R.tile v)) (q : P (R.tile (R.reverse v))) :
    C (A.vertex (R.anchor v)) = C (A.vertex (R.anchor (R.reverse v))) := by
  have same (d : R.Port) (hit : P (.inr (R.earlier d))) :
      C (A.vertex (R.earlier d).val) = C (A.vertex d.val) := by
    have own : R.owns P (R.earlier d).val := by rwa [owns,R.edge_tile]
    have f := flat _ (.inl own)
    have t := next_vertex R.ok (R.pre d.val)
    rw [R.inv.right] at t
    exact f.trans (congrArg C t).symm
  cases v with
  | edge d => exact flat _ (.inl p)
  | up v => exact same _ p
  | down v => exact (same _ q).symm

theorem joined (connected : (R.fan.mirror R.tile).Connected P) : A.Joined (R.keep P) := by
  intro C closed
  have flat : ∀ d, R.keep P d → C (A.vertex d) = C (A.End d) := by
    intro d u
    have t := closed _ ((R.symmetric _ d).mp u)
    rw [End,R.ok.dual] at t
    exact propext ⟨closed _ u,t⟩
  let L x := C (A.vertex (R.witness x))
  have val (x) (h : R.owns P x) : L (R.base x) = C (A.vertex x) :=
    (R.common flat (R.pick_tile _).symm h).symm
  have tint (v : R.Ray) (p : P (R.tile v)) : L (R.tile v) = C (A.vertex (R.anchor v)) := by
    rw [←R.base_anchor v] at p ⊢
    exact val _ p
  have localEq : (R.fan.mirror R.tile).Inside P L := by
    intro d p q
    exact (tint d p).trans ((R.within flat d p q).trans (tint _ q).symm)
  have choose : ∀ x, A.Active (R.keep P) x → ∃ t, P t ∧ C x = L t := by
    rintro _ ⟨d,h,rfl⟩
    rcases h with a|a
    · exact ⟨_,a,(val _ a).symm⟩
    · exact ⟨_,a,(flat _ (.inr a)).trans (val _ a).symm⟩
  intro x y hx hy p
  obtain ⟨u,a,s⟩ := choose x hx
  obtain ⟨v,b,t⟩ := choose y hy
  exact Eq.mp (s.trans ((connected _ localEq _ _ a b).trans t.symm)) p

noncomputable def side (w : (R.fan.mirror R.tile).Bond P) : A.Restriction face :=
  ⟨R.ok,R.keep P,R.symmetric P,R.some_side w,R.joined w.yes⟩

end Planar.QCircuit.Layout.Region
