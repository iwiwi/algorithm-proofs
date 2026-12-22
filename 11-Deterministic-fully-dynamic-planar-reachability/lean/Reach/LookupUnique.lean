module
public import Reach.RadixRun

@[expose] public section

/-! Reading functional lists of bindings, allowing repeated occurrences. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {v : X} {L : List (Nat × X)}

omit [Store X] in
theorem get_fold_save (t : Tree X) (h : (i,v) ∈ L ∨ t.get i = some v)
    (k : ∀ a, (i,a) ∈ L → a=v) : (L.foldl Tree.save t).get i = some v := by
  induction L generalizing t with
  | nil => exact h.resolve_left (by simp)
  | cons z L ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun a m => k a (List.mem_cons_of_mem _ m))
    rcases z with ⟨j,x⟩
    by_cases e : j=i
    · subst j
      have a := k x (by simp)
      exact .inr (by simp [Tree.save,Tree.get_set,a])
    rcases h with m|m
    · exact .inl ((List.mem_cons.mp m).resolve_left fun u => e (congrArg Prod.fst u.symm))
    exact .inr (by simp [Tree.save,Tree.get_set,e,m])

omit [Store X] in
theorem table_unique (h : ∀ a, (i,a) ∈ L ↔ v=a) : (table L).get i = some v :=
  get_fold_save _ (.inl ((h v).mpr rfl)) (fun _ m => ((h _).mp m).symm)

omit [Store X] in
theorem pack_le {u v : Nat} (q : v < n) (h : x*n+u ≤ y*n+v) :
    x ≤ y ∧ (x=y → u≤v) := by
  constructor
  · apply Nat.le_of_not_gt
    intro k
    have p := Nat.mul_le_mul_right n k
    rw [Nat.succ_mul] at p
    omega
  rintro rfl
  omega

end Reach.Alg
