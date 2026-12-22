module
public import Reach.GroupedWork

@[expose] public section

/-! Assemble all the per-key results, with an explicit dictionary for subsequent logarithmic retrieval. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {E : I → List (Nat × X)} {op : I → Nat → List X → Y}

theorem Quick.keys (e : Quick Γ E) :
    Makes Γ (fun i => Alg.keys (E i)) (fun i => (E i).length) := by
  apply (e.map (m:=fun _ => Prod.fst) (fun _ _ _ _ _ x => x.first)).join
  intro J Δ π p h
  exact (fast_unique h).relax (by intro j; simp)

def AtKey (Γ : Env I) (E : I → List (Nat × X)) (op : I → Nat → List X → Y) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (k : J → Nat), Link Γ Δ π →
    (∀ j, k j ∈ keys (E (π j))) → Quick Δ k →
    Quick Δ (fun j => (group (E (π j))).bucket (k j)) →
    Makes Δ (fun j => op (π j) (k j) ((group (E (π j))).bucket (k j)))
      (fun j => widths (E (π j)) (k j))

theorem Quick.batch (e : Quick Γ E) (g : AtKey Γ E op) :
    Makes Γ (fun i => Alg.batch (E i) (op i)) (fun i => (E i).length) := by
  apply e.keys.join
  intro J Δ π p k
  apply (p.lift e.group).join
  intro K Ω ρ h t
  have l := p.compose h
  let v i x := (x,op (π (ρ i)) x ((Alg.group (E (π (ρ i)))).bucket x))
  let B i := (E (π (ρ i))).length
  have b := (h.get k).thread (op:=v) (w:=fun i => widths (E (π (ρ i)))) (by
    intro M Ξ σ x r m q
    exact (q.cost _).pair (g _ _ _ (l.compose r) m q ((r.get t).bucket q)))
  apply (b.slow (((tinyConst Ω 2).multiplied B).weaken (fun i => widths_bill _))).join
  intro M Ξ σ r y
  exact y.table.relax (by intro i; rw [List.length_map]; exact keys_size _)

end Reach.Alg
