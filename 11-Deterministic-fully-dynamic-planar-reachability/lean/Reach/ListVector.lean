module
public import Reach.SweepPairs

@[expose] public section

/-! Converting lists to zero-based sparse vectors. Both present and out-of-range reads are specified. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {s : List (Nat × X)} {v : X}

omit [Store X] in
theorem absent_save (t : Tree X) (a : ∀ x, (i,x) ∉ s) :
    (s.foldl Tree.save t).get i = t.get i := by
  induction s generalizing t with
  | nil => rfl
  | cons z s ih =>
    have e : z.1 ≠ i := fun h => a z.2 (List.mem_cons.mpr (.inl (Prod.ext h.symm rfl)))
    rw [List.foldl_cons,ih _ (fun x m => a x (.tail _ m))]
    simp [Tree.save,Tree.get_set,e]

omit [Store X] in
theorem table_spec {f' : Option X} (h : ∀ x, (i,x) ∈ s ↔ f' = some x) :
    (table s).get i = f' := by
  cases e : f' with
  | none =>
    have l : ∀ x, (i,x) ∉ s := by intro x q; have := (h x).mp q; rw [e] at this; contradiction
    rw [table,absent_save _ l,Tree.tip_get]
  | some v =>
    apply table_unique
    intro x
    rw [h,e,Option.some.injEq]

def vector (L : List X) := table (L.zipIdx.map Prod.swap)

omit [Store X] in
theorem vector_get (L : List X) (i : Nat) : (vector L).get i = L[i]? := by
  apply table_spec
  intro x
  rw [List.mem_map,←List.mk_mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨⟨z,j⟩,m,t⟩ => by cases t; exact m,fun h => ⟨_,h,rfl⟩⟩

theorem Quick.vector (q : Quick Γ L) (k : bounded Γ.size (fun i => (L i).length)) :
    Makes Γ (fun i => Alg.vector (L i)) (fun i => (L i).length) := by
  apply (q.zipIdx k).join
  intro J Δ π p z
  apply ((z.map (m:=fun _ => Prod.swap) (fun _ _ _ _ _ x => x.second.pair x.first)).relax
    (b:=fun j => (L (π j)).length) (by intro i; simp)).join
  intro K Ω ρ h w
  exact w.table.relax (by intro i; simp)

theorem read_vector (t : Quick Γ (fun i => vector (L i))) (x : Quick Γ a) :
    Quick Γ (fun i => (L i)[a i]?) :=
  (t.get x).congr fun _ => vector_get _ _

theorem read_point {l : I → List Nat} (t : Quick Γ (fun i => vector (l i))) (x : Quick Γ a) :
    Quick Γ (fun i => Same.point (l i) (a i)) :=
  (read_vector t x).getD (constant _ 0)

end Reach.Alg
