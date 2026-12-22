module
public import Reach.ChaseLine

@[expose] public section

/-! The loop checks equality, follows one pointer and pushes one word. The initial list is empty. -/
namespace Reach.Chase
open Tape Alg Word
variable {X Y I J K : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {f : Nat → Nat} {x y z i j k n : Nat} {L R : List Nat}
variable {f : I → Nat → Nat} {x y t : I → Nat} {L : I → List Nat}

theorem run_reverse (h : Access Γ f) (u : Quick Γ x) (v : Quick Γ y) (b : bounded Γ.size L)
    (e : ∀ i, Until (f i) (x i) (y i) (L i)) :
    Makes Γ (fun i => (L i).reverse) (fun i => (L i).length) := by
  let P i := invariant (f i) (y i) (L i)
  have s : BoundedOn Γ.size P := by
    have d : bounded Γ.size (fun i => y i :: L i) :=
      ((v.keep b).cons (Ext.last b)).bound
    refine bounded.pair (f:=fun i : State P => i.val.2.1) (g:=fun i => i.val.2.2) ?_ ?_
    · exact (d.reindex (fun i : State P => i.val.1)).mem (fun i => (in_list i.property).1)
    exact (b.reindex (fun i : State P => i.val.1)).subset (fun i => (in_list i.property).2)
  have p : Progress P (fun i => check (y i)) (fun i => go (f i)) (fun i _ => (L i).reverse)
      (fun _ _ => 0) (fun i => left (L i)) := by
    refine ⟨fun _ _ d w => ⟨(move d w).1,rfl,?_⟩,fun _ _ _ _ => Nat.zero_le _⟩
    rw [Nat.zero_add]; exact (move d w).2
  apply while_do (u.pair (empty _)) s (fun i => ⟨_,e i,rfl⟩) p
  · intro J Δ π a k q _
    exact (q.first.eqNat (k.get v)).neg
  · intro J Δ π a k q _
    exact (h _ _ _ k q.first).pair (q.first.cons q.second)
  · intro J Δ π a k q z
    exact q.second.congr (fun i => done (z i).1 (z i).2)
  · exact Soft.point (by intro i; simp [left])
  intro; rfl

theorem run (h : Access Γ f) (u : Quick Γ x) (v : Quick Γ y) (b : bounded Γ.size L)
    (e : ∀ i, Until (f i) (x i) (y i) (L i)) :
    Makes Γ L (fun i => (L i).length) := by
  apply (run_reverse h u v b e).join
  intro J Δ π p w
  exact (w.reverse.congr (fun _ => List.reverse_reverse _)).relax (by intro; simp)

noncomputable def around (f : Nat → Nat) (x : Nat) := x::follow f (f x) x

theorem circle {f' : Nat → Nat} {x' : Nat} {L' : List Nat} (h : Ring f' x' L') : around f' x' = L' := by
  cases L' with
  | nil => exact False.elim (by simpa using h.start)
  | cons y L =>
    obtain ⟨rfl,t⟩ := step_line h.line
    exact congrArg (List.cons _) (follows ⟨t,rfl,fun _ m e =>
      (List.nodup_cons.mp h.once).1 (e ▸ m)⟩)

end Reach.Chase
