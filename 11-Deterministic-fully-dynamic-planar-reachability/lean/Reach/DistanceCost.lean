module
public import Reach.DistanceStep

@[expose] public section

/-! A single uniform program computes levels, including the adjacency indexing and queue allocation. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

variable {G : I → Wave.Arcs} {Q : I → State} {W : I → List Nat}

theorem quick_bfs (e : Quick Γ G) (r : Quick Γ W)
    (z : bounded Γ.size (fun i => (G i).length + (W i).length)) :
    Makes Γ (fun i => bfs (G i) (W i)) (fun i => (G i).length + (W i).length) := by
  let n i := (G i).length + (W i).length
  have w : Quick Γ (fun i => fresh (W i)) :=
    (leaf _).pair ((constant _ 0).pair (r.pair (empty _)))
  have m : bounded Γ.size (fun i => (fresh (W i)).2.1 + rank (G i) (fresh (W i))) := by
    apply ((((constant _ 3).bound.mul z).add (constant _ 1).bound)).le
    intro i; rw [fresh,Nat.zero_add]; exact fresh_rank ..
  obtain ⟨c,k⟩ := e.bound.common (w.bound.pair m)
  apply (e.group.relax (b:=n) (fun _ => Nat.le_add_right ..)).join
  intro J Δ π p d
  let P j := validAt (words (Γ.size (π j)) c) (G (π j))
  have sm : BoundedOn Δ.size P := bounded.fromCases ⟨c,by
    intro j q a; rw [p.size]; exact a.1⟩
  have t : Progress P (fun _ => loop) (fun j => step (G (π j))) (fun j => run (G (π j)))
      (fun j => cost (G (π j))) (fun j => rank (G (π j))) := by
    constructor
    · intro j q a l
      exact ⟨valid_move (k _).1 (k _).2.1 a l,
        ((run.eq_1 _ _).trans (dite_eq_left l)).symm,decreases _ _ l⟩
    intro j q a l
    simp [loop] at l; rw [cost,l.1]; exact Nat.zero_le _
  apply while_do (p.get w) sm (fun _ => (k _).2.2) t
  · exact fun _ _ _ _ v _ => fast_loop v
  · exact fun _ _ _ u v _ => fast_step (u.get d) v
  · intro K Ω ρ x u a y
    exact (a.first.congr (by
      intro j; dsimp only; rw [run.eq_1,dite_eq_right (Bool.eq_false_iff.mp (y j).2)])).cost _
  · exact ((tinyConst Δ 3).multiplied (fun j => n (π j))).zero_add.weaken
      (fun _ => fresh_rank ..)
  exact fun _ => rfl

end Reach.Distance
