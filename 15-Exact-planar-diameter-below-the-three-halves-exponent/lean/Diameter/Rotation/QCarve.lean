module

public import Diameter.Rotation.QPush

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

noncomputable def faceCount (G : A.Sphere face n h f) :=
  let J := G.darts.subtype s.keep
  J.count (fun d => QFace.label J s.small.next d = d)

noncomputable def subSphere (G : A.Sphere face n h f) :
    s.small.Sphere s.label (G.vertices.count (A.Active s.keep))
      (G.darts.count s.keep) (s.faceCount G) :=
  let J := G.darts.subtype s.keep
  let ok := s.valid G.darts
  let K := J.faceKeys ok.regions
  ⟨ok,G.vertices.subtype _,J,K,by
    obtain ⟨u,v,w⟩ := s.partition G
    exact w.euler (G.vertices.subtype (A.Active s.keep)) J K⟩

end Restriction

namespace Region
open Ray

variable (R : A.Region face) (G : A.Sphere face n h f) {P : R.Tile → Prop}

def seam (P : R.Tile → Prop) (d : D) := R.owns P d ≠ R.owns P (A.rev d)

noncomputable def boundary (P : R.Tile → Prop) :=
  (R.rays G).count (R.fan.Cross R.tile P)

theorem seam_bound (P : R.Tile → Prop) :
    G.darts.count (R.seam P) ≤ R.boundary G P :=
  G.darts.image_bound (R.rays G) edge (fun _ h => h) (fun _ _ e => Ray.edge.inj e)

theorem reverse_bound (P : R.Tile → Prop) : R.boundary G (Neg P) = R.boundary G P := by
  have e : R.fan.Cross R.tile (Neg P) = R.fan.Cross R.tile P := by
    funext d
    exact propext (neg_cut (R.fan.mirror R.tile) P d)
  unfold boundary
  rw [e]

theorem cost_darts (P : R.Tile → Prop) :
    G.darts.count (R.keep P) ≤ G.darts.count (R.owns P) + R.boundary G P := by
  have cover : ∀ d, R.keep P d → R.owns P d ∨ R.seam P d := by
    rintro d (p|p)
    · exact .inl p
    · by_cases hit : R.owns P d
      · exact .inl hit
      · exact .inr (fun eq => hit (Eq.mpr eq p))
  exact Nat.le_trans (G.darts.many cover) (Nat.add_le_add_left (R.seam_bound G P) _)

noncomputable def newPorts (w : (R.fan.mirror R.tile).Bond P) :=
  ((R.side w).subSphere G).darts.count (R.child G w).port

noncomputable def newHoles (w : (R.fan.mirror R.tile).Bond P) :=
  ((R.side w).subSphere G).faces.count (R.child G w).hole

def oldPorts (P : R.Tile → Prop) (d) := R.port d ∧ R.owns P d

theorem cost_ports (w : (R.fan.mirror R.tile).Bond P) :
    R.newPorts G w ≤ G.darts.count (R.oldPorts P) + R.boundary G P := by
  let kept (d) := R.oldPorts P d ∨ R.seam P d
  have cut : ∀ d : (R.side w).Dart, (R.child G w).port d → kept d.val := by
    intro d yes
    by_cases hit : R.owns P d.val
    · exact .inl ⟨((R.child_port G w d).mp yes).resolve_right (fun t => t hit),hit⟩
    · have rev : R.owns P (A.rev d.val) := (show R.keep P d.val from d.property).resolve_left hit
      exact .inr (fun eq => hit (Eq.mpr eq rev))
  have a := G.darts.subtype_bound (R.side w).keep ((R.side w).subSphere G).darts
    (R.child G w).port kept cut
  exact Nat.le_trans a (Nat.le_trans (G.darts.many (P:=kept) (Q:=R.oldPorts P) (R:=R.seam P)
    (fun _ h => h)) (Nat.add_le_add_left (R.seam_bound G P) _))

theorem cost_holes (w : (R.fan.mirror R.tile).Bond P) :
    R.newHoles G w ≤ G.faces.count (R.retained P)+1 :=
  R.holes G w _

theorem sum_darts (P : R.Tile → Prop) :
    G.darts.count (R.keep P) + G.darts.count (R.keep (Neg P)) ≤
      h + 2*R.boundary G P := by
  have a := R.cost_darts G P
  have b := R.cost_darts G (Neg P)
  rw [R.reverse_bound] at b
  have l : G.darts.count (R.owns P) + G.darts.count (R.owns (Neg P)) = h :=
    G.darts.opposite (R.owns P)
  omega

theorem sum_ports (w : (R.fan.mirror R.tile).Bond P) :
    R.newPorts G w + R.newPorts G (R.other w) ≤
      G.darts.count R.port + 2*R.boundary G P := by
  have a := R.cost_ports G w
  have b := R.cost_ports G (R.other w)
  rw [R.reverse_bound] at b
  have l : G.darts.count (R.oldPorts P) + G.darts.count (R.oldPorts (Neg P)) =
      G.darts.count R.port := G.darts.split R.port R.base P
  omega

theorem sum_holes (w : (R.fan.mirror R.tile).Bond P) :
    R.newHoles G w + R.newHoles G (R.other w) ≤ G.faces.count R.hole + 2 := by
  have a := R.cost_holes G w
  have b := R.cost_holes G (R.other w)
  have l : G.faces.count (R.retained P) + G.faces.count (R.retained (Neg P)) =
      G.faces.count R.hole := G.faces.split R.hole R.ballot P
  omega

end Region
end Planar.QCircuit.Layout
