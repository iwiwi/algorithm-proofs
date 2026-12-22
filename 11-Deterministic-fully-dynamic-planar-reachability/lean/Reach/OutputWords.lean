module
public import Reach.PaperWords

@[expose] public section

/-! Transport of word bounds through uniformly computable functions. These lemmas concern field sizes only. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {op : I → X → Y}

theorem bounded.transform (q : bounded Γ.size L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → bounded Δ.size (fun j => op (π j) (x j))) :
    bounded Γ.size (fun i => (L i).map (op i)) := by
  let P := {z : I × X // z.2 ∈ L z.1}
  let π : P → I := fun z => z.val.1
  let x : P → X := fun z => z.val.2
  have s : bounded (Γ.size ∘ π) x := (q.reindex π).mem (fun z => z.property)
  obtain ⟨c,v⟩ := h _ π x (Link.slot s) (fun z => z.property) (atSlot s)
  apply bounded.list
  refine ⟨c,fun i y m => ?_⟩
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
  exact v ⟨(i,a),u⟩

theorem bounded.zip (q : bounded Γ.size L) (u : bounded Γ.size (fun i => (L i).length)) :
    bounded Γ.size (fun i => (L i).zipIdx) :=
  ((Ext.last (Γ:=Γ) q).zipIdx u).bounded

theorem bounded.range (q : bounded Γ.size a) :
    bounded Γ.size (fun i => List.range (a i)) :=
  (Ext.last (Γ:=Γ) q).range.bounded


end Reach.Alg
