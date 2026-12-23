module

public import Diameter.Saturation

@[expose] public section

/-!
# Certifying a map assembled from polygonal faces

A construction often gives the face permutation and the two ends
of each dart directly. Euler equality proves that the proposed vertex
labels have not identified separate stars.
-/

namespace Diameter.StitchMap

open Planar.QCircuit Planar.Target Planar.Credit Islands

variable {V D F R : Type} {n h f m : Nat} {A : Layout V D} {face : D → F}
  {u : D → R}

theorem bijective (I : Index R m) (J : Index V n) (g : R → V)
    (onto : ∀ y, ∃ x, g x = y) (le : m ≤ n) (x y : R) (e : g x = g y) : x = y := by
  have pos (y : V) : 1 ≤ tally I g y := by
    obtain ⟨a,rfl⟩ := onto y
    exact tally_pos I g a
  have eq : total (fun _ => 1) J.list = total (tally I g) J.list := by
    apply Nat.le_antisymm (total_le _ _ _ (fun i _ => pos i))
    rw [sum_tally,total_const,Nat.one_mul,J.length]
    exact le
  exact tally_single (total_equal (fun y => pos y) eq (J.all (g x))).symm e

theorem regular (I : Index V n) (J : Index D h) (K : Index F f)
    (p : Orbits A.rot u) (both : ∀ d, A.rev (A.rev d) = d)
    (diff : ∀ d, A.rev d ≠ d) (reg : Orbits A.next face)
    (fixed : ∀ d, A.vertex (A.rot d) = A.vertex d)
    (onto : ∀ x, ∃ d, A.vertex d = x) (connected : (A.mirror face).Linked)
    (euler : 2*(n+f) = h+4) (d : D) : A.Valid face := by
  let q : R → D := fun x => (p.full x).choose
  let g : R → V := fun x => A.vertex (q x)
  have atQ (e) : g (u e) = A.vertex e :=
    Along.invariant fixed ((p.iff ..).mp (p.full (u e)).choose_spec)
  have all (x) : ∃ y, g y = x := by
    obtain ⟨y,rfl⟩ := onto x
    exact ⟨_,atQ y⟩
  have next : (A.mirror face).next = A.rot := by
    funext d
    simp [Layout.mirror,Layout.next,both]
  have ok : (A.mirror face).Valid u :=
    ⟨both,diff,reg,by rw [next]; exact p,connected⟩
  let T := J.faceKeys p
  have lim := euler_bound ok (face d) K J T
  have star : Orbits A.rot A.vertex := by
    refine ⟨onto,fun x y => ⟨fun eq => ?_,Along.invariant fixed⟩⟩
    apply (p.iff ..).mp
    apply bijective T I g all _ _ _ ((atQ x).trans (eq.trans (atQ y).symm))
    omega
  have v : (A.mirror face).Valid A.vertex :=
    ⟨both,diff,reg,by rw [next]; exact star,connected⟩
  exact ⟨both,diff,star,reg,fun P h => Layout.mirror_link v P h⟩

theorem valid (I : Index V n) (J : Index D h) (K : Index F f)
    (both : ∀ d, A.rev (A.rev d) = d)
    (diff : ∀ d, A.rev d ≠ d) (reg : Orbits A.next face)
    (fixed : ∀ d, A.vertex (A.rot d) = A.vertex d)
    (onto : ∀ x, ∃ d, A.vertex d = x) (connected : (A.mirror face).Linked)
    (euler : 2*(n+f) = h+4) (d : D) : A.Valid face := by
  have one (x y) (eq : A.rot x = A.rot y) : x = y := by
    have e : A.next (A.rev x) = A.next (A.rev y) := by rw [Layout.next,Layout.next,both,both,eq]
    have b := J.onto_inj reg.onto _ _ e
    rw [←both x,b,both]
  exact regular I J K (J.moves one) both diff reg fixed onto connected euler d

end Diameter.StitchMap
