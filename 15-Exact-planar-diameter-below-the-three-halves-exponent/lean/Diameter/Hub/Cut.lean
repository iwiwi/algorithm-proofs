module

public import Diameter.Hub.Search
public import Diameter.Average.Full

@[expose] public section

/-!
# Bounds and preprocessing of the core metric
-/

namespace Diameter.Hub

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average Phase

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f W : Nat}
  {G H : Graph X} {p a b : X → Int} {o : X} {Z : X → X → Int} {w : Y → Int}
  {u : Y → Nat}

theorem lengthBound (I : Index X n) (e : Reduction A w G (universal n) n)
    {x y z} (m : Shortest G x y z) : z.natAbs ≤ Phase.size n := by
  obtain ⟨_,l,b⟩ := m.1.bounded I e.small
  obtain ⟨_,rev⟩ := e.full y x
  obtain ⟨_,p,c⟩ := rev.bounded I e.small
  have := m.2 _ l
  have := e.safe x _ (m.1.append p)
  unfold Phase.size
  omega

theorem prepare (S : A.Sphere face n h f)
    (r : Realizes H Z) (toward : ∀ x, Shortest H x o (p x))
    (e : Reduction A w H (universal n) n)
    (avg : ∃ s, 0 < s ∧ Lattice H s ∧ sumOf (trips A Z) S.darts.list ≤ 12*n*W*s)
    (direct : ∀ i, (u i : Int) = onEdge A Z p i)
    (limit : ∀ i, u i ≤ universal n) : Phase.Ready A S.darts n W u (slack Z p) := by
  obtain ⟨s,pos,lat,c⟩ := avg
  have t : Phase.light S.darts u n W := by
    refine ⟨s,pos,multiples r toward lat direct,Nat.le_trans (sumOf_le ?_) c⟩
    intro i _
    have a := (small_edge r toward A i).2
    rw [←direct] at a
    omega
  refine ⟨?_,direct,fun i => Nat.le_trans (limit i) (by unfold universal allowance Phase.size;omega),t⟩
  apply Phase.realize r e.sub _ _ _ direct
  · intro x;unfold slack;rw [r.self];omega
  · intro x y z
    have := (r x z).2 _ ((r x y).1.append (r y z).1)
    unfold slack;omega
  intro x y z eq
  unfold slack
  omega

end Diameter.Hub
