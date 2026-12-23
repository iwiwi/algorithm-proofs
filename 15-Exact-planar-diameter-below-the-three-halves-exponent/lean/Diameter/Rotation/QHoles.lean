module

public import Diameter.Rotation.QPersist

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

namespace Restriction
variable (s : A.Restriction face)

noncomputable def image (x : F) : s.Face := s.label (s.visible x).choose

theorem image_eq (G : A.Sphere face n h f) {x y} (p : s.Same x y) : s.image x = s.image y := by
  apply (s.labels G _ _).mpr
  intro Q keep
  exact ((s.visible x).choose_spec Q keep).symm.trans
    ((p Q keep).trans ((s.visible y).choose_spec Q keep))

theorem original (G : A.Sphere face n h f) (d : s.Dart) :
    s.image (face d.val) = s.label d :=
  (s.labels G _ _).mpr (fun Q keep => ((s.visible _).choose_spec Q keep).symm)

end Restriction

namespace Region
open Ray

variable (R : A.Region face) {P : R.Tile → Prop}

def underlying : R.Tile → F
  | .inl x => x.val
  | .inr d => face d.val

theorem of_base (d) : R.underlying (R.base d) = face d := by
  unfold base
  split <;> rfl

theorem unchosen (w : (R.fan.mirror R.tile).Bond P)
    {x y : R.Tile} (u : ¬P x) (v : ¬P y) :
    (R.side w).Same (R.underlying x) (R.underlying y) := by
  intro Q glue
  let C t := Q (R.underlying t)
  have step : (R.fan.mirror R.tile).Inside (Neg P) C := by
    intro d a b
    change ¬P (R.tile d) at a
    change ¬P (R.tile (R.reverse d)) at b
    change C (R.tile d) = C (R.tile (R.reverse d))
    cases d with
    | edge e =>
      have gone : ¬ R.keep P e := fun p => p.elim a b
      unfold C
      rw [tile,reverse,tile,R.of_base,R.of_base]
      exact glue _ gone
    | up p => exact congrArg Q (R.pre_same _)
    | down p => exact congrArg Q (R.pre_same _).symm
  exact w.no C step x y u v

include R in
theorem low_corner (e : D → Nat) (x : F) :
    ∃ d, face d = x ∧ ∀ u, face u = x → e d ≤ e u := by
  obtain ⟨d,h⟩ := R.ok.regions.full x
  obtain ⟨_,⟨v,g,rfl⟩,m⟩ := least_witness (fun k => ∃ u, face u = x ∧ e u = k)
    (c:=e d) ⟨d,h,rfl⟩
  exact ⟨v,g,fun u a => m (e u) ⟨u,a,rfl⟩⟩

noncomputable def delegate (x : F) :=
  match R.stamp with
  | none => (R.ok.regions.full x).choose
  | some e => (R.low_corner e x).choose

theorem delegate_on (x : F) : face (R.delegate x) = x := by
  unfold delegate
  split
  · exact (R.ok.regions.full x).choose_spec
  · exact (R.low_corner _ x).choose_spec.1

theorem delegate_le {e : D → Nat} (ord : R.stamp = some e) (x : F) (u : D) (onFace : face u = x) :
    e (R.delegate x) ≤ e u := by
  rw [delegate,ord]
  exact (R.low_corner e x).choose_spec.2 u onFace

noncomputable def ballot (x : F) := R.base (R.delegate x)

theorem voter (x : F) : R.underlying (R.ballot x) = x :=
  (R.of_base _).trans (R.delegate_on x)

def retained (P : R.Tile → Prop) (x : F) := R.hole x ∧ P (R.ballot x)

variable (G : A.Sphere face n h f) (w : (R.fan.mirror R.tile).Bond P)

theorem hole_source (t : R.Tile) (no : ¬P t) (y : (R.side w).Face)
    (lost : (R.child G w).hole y) :
    y = (R.side w).image (R.underlying t) ∨
      ∃ x, R.retained P x ∧ y = (R.side w).image x := by
  let s := R.side w
  obtain ⟨d,rfl⟩ := (s.valid G.darts).regions.full y
  have hit := (R.is_hole G w d).mp lost
  rw [←s.original G d]
  rcases hit with h|h
  · by_cases keep : P (R.ballot (face d.val))
    · exact .inr ⟨_,⟨h,keep⟩,rfl⟩
    · have z := R.unchosen w keep no
      rw [R.voter] at z
      exact .inl (s.image_eq G z)
  · have z := R.unchosen (x:=R.base d.val) w h no
    rw [R.of_base] at z
    exact .inl (s.image_eq G z)

theorem holes {k : Nat} (I : Index (R.side w).Face k) :
    I.count (R.child G w).hole ≤ G.faces.count (R.retained P)+1 := by
  let s := R.side w
  obtain ⟨d,h⟩ := R.some_side (R.other w)
  obtain ⟨t,no⟩ : ∃ t, ¬P t := h.elim (fun m => ⟨_,m⟩) (fun m => ⟨_,m⟩)
  let xs := G.faces.select (R.retained P)
  have cover : ∀ y, (R.child G w).hole y →
      y ∈ s.image (R.underlying t) :: xs.map s.image := by
    intro y h
    rcases R.hole_source G w t no y h with eq|⟨v,p,eq⟩
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨v,(G.faces.mem _ _).mpr p,eq.symm⟩))
  have z := I.cover cover
  rw [List.length_cons,List.length_map,G.faces.len] at z
  exact z

theorem hole_limit {k : Nat} (I : Index (R.side w).Face k) :
    I.count (R.child G w).hole ≤ G.faces.count R.hole+1 :=
  Nat.le_trans (R.holes G w I) (Nat.add_le_add_right
    (G.faces.mono _ (fun _ p => p.1)) _)

end Region
end Planar.QCircuit.Layout
