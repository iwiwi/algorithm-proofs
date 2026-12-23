module

public import Diameter.Rotation.QCarve

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

inductive Phase where
  | size | marks | holes
deriving DecidableEq

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
namespace Region
open Ray

variable (R : A.Region face) (G : A.Sphere face n h f) {P : R.Tile → Prop}

noncomputable def votes : Phase → R.Tile → Nat
  | .size => G.darts.push (fun _ => True) R.base
  | .marks => G.darts.push R.port R.base
  | .holes => G.faces.push R.hole R.ballot

noncomputable def tally : Phase → Nat
  | .size => h
  | .marks => G.darts.count R.port
  | .holes => G.faces.count R.hole

noncomputable def share (P : R.Tile → Prop) : Phase → Nat
  | .size => G.darts.count (R.owns P)
  | .marks => G.darts.count (R.oldPorts P)
  | .holes => G.faces.count (R.retained P)

noncomputable def childLoad (w : (R.fan.mirror R.tile).Bond P) : Phase → Nat
  | .size => G.darts.count (R.keep P)
  | .marks => R.newPorts G w
  | .holes => R.newHoles G w

theorem total_votes (k : Phase) :
    (R.tiles G).weight (R.votes G k) = R.tally G k := by
  cases k <;> simp only [votes,tally,Index.push_weight,Index.everything]

theorem picked (P : R.Tile → Prop) (k : Phase) :
    (R.tiles G).mass (R.votes G k) P = R.share G P k := by
  cases k <;> simp only [votes,share,Index.push_mass,true_and] <;> rfl

theorem three (t : R.Tile) (U : D → Prop) : G.darts.push U R.base t ≤ 3 := by
  let p : R.Ray := edge (R.witness t)
  let q := R.fan.next p
  let r := R.fan.next q
  have h : ∀ d, U d ∧ R.base d = t → d ∈ [R.anchor p,R.anchor q,R.anchor r] := by
    rintro d ⟨_,e⟩
    have hit : R.tile p = R.tile (edge d) := (R.pick_tile t).trans e.symm
    rcases corner R.valid R.tri hit with l|l|l
    · exact List.mem_cons.mpr (.inl (congrArg R.anchor l))
    · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (congrArg R.anchor l))))
    · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
        (List.mem_cons.mpr (.inl (congrArg R.anchor l))))))
  exact G.darts.cover h

theorem weights (k : Phase) (v : R.Tile) : R.votes G k v ≤ 3 := by
  cases k with
  | size | marks => exact R.three G v _
  | holes =>
    have hit (x) (p : R.hole x ∧ R.ballot x = v) : x ∈ [R.underlying v] := by
      rw [←p.2,R.voter]
      exact List.mem_cons_self ..
    exact Nat.le_trans (G.faces.cover hit) (by simp)

def sepCost (h : Nat) := 40 * Layout.side h + 2

theorem fit_cost :
    10*Layout.side (h+(G.darts.count R.port+G.darts.count R.port))+2 ≤ sepCost h := by
  let p := G.darts.count R.port
  have small : p ≤ h := G.darts.bound _
  have high := (side_bounds (h+(p+p))).2.2
  have low := (side_bounds h).2.1
  have b : Layout.side (h+(p+p)) ≤ 4*Layout.side h := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [Nat.mul_mul_mul_comm 4]
    have b := (side_bounds h).1
    have g := Nat.mul_self_le_mul_self b
    omega
  exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 10 b) (by omega)) _

theorem ballot_split (large : 12 ≤ h) (k : Phase) :
    ∃ P, (R.fan.mirror R.tile).Bond P ∧ R.boundary G P ≤ 40*Layout.side h+2 ∧
      12*R.share G P k ≤ 11*R.tally G k+12 ∧
      12*R.share G (Neg P) k ≤ 11*R.tally G k+12 := by
  let l := if 12 ≤ R.tally G k then k else Phase.size
  have b : 12 ≤ R.tally G l := by
    unfold l
    split
    · assumption
    · exact large
  have q : (R.tiles G).weight (R.votes G l) ≥ 12 := by rwa [R.total_votes]
  obtain ⟨P,t⟩ := separator (R.starSphere G) R.tri R.no_loop (R.votes G l)
    (show 0 < (R.tiles G).weight _ by omega)
    (fun x => show 4*R.votes G l x ≤ (R.tiles G).weight _ from by
      have := R.weights G l x; omega)
  have len : R.boundary G P ≤ 40*Layout.side h+2 := by
    have lim := R.fit_cost G
    unfold sepCost at lim
    exact Nat.le_trans t.size (by omega)
  refine ⟨P,t.bond,len,?_⟩
  by_cases kl : 12 ≤ R.tally G k
  · have el : l = k := ite_eq_left kl
    have eq := (R.tiles G).split_mass (R.votes G l) P
    have h0 : Balanced (R.tiles G) (R.votes G l) 12 P := t.balance
    unfold Balanced at h0
    rw [el,R.picked,R.picked,R.total_votes] at eq h0
    omega
  · have upper (v) : R.share G v k ≤ R.tally G k := by
      rw [←R.picked,←R.total_votes]
      exact (R.tiles G).sub _ _
    have := upper P
    have := upper (Neg P)
    omega

end Region
end Planar.QCircuit.Layout
