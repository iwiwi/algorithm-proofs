module

public import Diameter.Rotation.QBalance

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target Planar.Credit

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f i j k t : Nat}
  {a : A.Tree} {s : Stripe a face} {P Q R : F → Prop} {d e : D} {x y : F}

def Light (I : Index F f) (w : F → Nat) (P : F → Prop) :=
  12 * I.mass w P ≤ I.weight w

def Giant (a : A.Tree) (face : D → F) (I : Index F f) (w : F → Nat) (i : Nat) :=
  ∃ x, 11 * I.weight w < 12 * I.mass w (Ice a face i x)

theorem ice_mono (le : i ≤ j) (p : Ice a face j x y) : Ice a face i x y := by
  have relax (z) (h : Cold a face j z) : Cold a face i z :=
    fun d e => Nat.le_trans le (h d e)
  exact ⟨relax _ p.1,relax _ p.2.1,fun q h =>
    p.2.2 q (fun d u v => h d (relax _ u) (relax _ v))⟩

theorem giant_last (G : A.Sphere face n h f) (a : A.Tree) (w : F → Nat)
    (pos : 0 < G.faces.weight w) :
    ∃ t, (∀ i, i ≤ t → Giant a face G.faces w i) ∧
      (∀ j, t < j → ¬Giant a face G.faces w j) := by
  let H := Giant a face G.faces w
  have back : ∀ i j, i ≤ j → H j → H i := by
    rintro i j le ⟨x,h⟩
    exact ⟨x,Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ (G.faces.mono w
      (fun _ hit => ice_mono le hit)))⟩
  let x := face (a.pick a.root)
  have first : H 0 := by
    have full : Ice a face 0 x = fun _ => True := by
      funext y
      have cold : ∀ w, Cold a face 0 w := fun _ _ _ => Nat.zero_le _
      refine propext (iff_true_intro ⟨cold _,cold _,fun Q h => ?_⟩)
      exact propext (uniform (full G.toValid.mirror)
        (fun d _ => Iff.of_eq (h d (cold _) (cold _))) _ _)
    refine ⟨x,?_⟩
    rw [full,G.faces.all_mass]
    omega
  let cap := total a.depth G.vertices.list
  have top : ¬H (cap+1) := by
    rintro ⟨y,l⟩
    obtain ⟨d,h⟩ := G.regions.full y
    have none : ∀ z, ¬Ice a face (cap+1) y z := by
      intro z p
      have hi := p.1 d h
      have low : a.depth (A.vertex d) ≤ cap := dominates _ (G.vertices.all _)
      omega
    rw [G.faces.zero w none] at l
    omega
  obtain ⟨t,no,low⟩ := least_witness (fun i => ¬H i) top
  have nt : t ≠ 0 := fun eq => no (eq ▸ first)
  exact ⟨t-1,fun i hi => Classical.byContradiction fun bad =>
    Nat.not_le_of_lt (by omega) (low i bad),
    fun j hj q => no (back _ _ (by omega) q)⟩

structure Short (G : A.Sphere face n h f) (w : F → Nat) (bound : Nat) (B : F → Prop) : Prop where
  bond : (A.mirror face).Bond B
  balance : Balanced G.faces w 12 B
  size : G.darts.count (A.Cross face B) ≤ bound

theorem choose_zones (G : A.Sphere face n h f) (tri : A.Tri) (simple : A.Loopless)
    (w : F → Nat) (pos : 0 < G.faces.weight w) (c : Cycle a face P e)
    (pt : 0 < t) (gt : h ≤ t*t) :
    (∃ B, Short G w (10*t+2) B) ∨
    ∃ s : Stripe a face, Fits s P e ∧
      Light G.faces w s.bottom ∧ Light G.faces w s.top ∧
      G.darts.count (Horizontal a s.lo) ≤ t ∧ G.darts.count (Horizontal a s.hi) ≤ t ∧
      s.hi ≤ s.lo + 2*t := by
  obtain ⟨l,early,late⟩ := giant_last G a w pos
  obtain ⟨lo,u,v,slo⟩ := cheap_before a simple G.darts l pt gt
  obtain ⟨hi,j,k,shi⟩ := cheap_after a G.darts (l+1) pt gt
  obtain ⟨x,hx⟩ := early lo u
  have outside := late hi j
  by_cases light : ∀ y, Light G.faces w (Ice a face hi y)
  · right
    obtain ⟨s,left,right,bot,top,_,good⟩ := c.select tri (show lo < hi by omega) x
    refine ⟨s,good,?_,?_,by rwa [left],by rwa [right],by omega⟩
    · unfold Light
      rw [bot]
      have := G.faces.split_mass w (Ice a face lo x)
      omega
    · rcases top with q|q
      · unfold Light; rw [G.faces.zero w q]; omega
      · rw [q]; exact light _
  · left
    have no : ∃ y, ¬Light G.faces w (Ice a face hi y) :=
      Classical.byContradiction fun a => light (fun y => Classical.byContradiction fun u => a ⟨y,u⟩)
    obtain ⟨y,large⟩ := no
    let B := Ice a face hi y
    have left : G.faces.weight w < 12*G.faces.mass w B := Nat.lt_of_not_le large
    have len : 12*G.faces.mass w B ≤ 11*G.faces.weight w :=
      Nat.le_of_not_lt (fun h => outside ⟨y,h⟩)
    have sum := G.faces.split_mass w B
    obtain ⟨u,hu⟩ := G.faces.nonempty w (P:=B) (by omega)
    obtain ⟨v,hv⟩ := G.faces.nonempty w (P:=Neg B) (by omega)
    have yes : (A.mirror face).Connected B := Component.connected G.toValid.mirror _ _
    have rim := upper_rim G.toValid tri c.bfs (show 0 < hi by omega) y
    have small : G.darts.count (A.Cross face B) ≤ G.darts.count (Horizontal a hi) :=
      G.darts.mono _ rim.level
    exact ⟨B,⟨⟨yes,rim.outer,change G.toValid.mirror hu hv⟩,⟨by omega,by omega⟩,by omega⟩⟩

end Planar.QCircuit.Layout
