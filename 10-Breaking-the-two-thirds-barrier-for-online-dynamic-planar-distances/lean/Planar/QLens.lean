module
public import Planar.QPerimeter

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout Planar.QStage Planar.Credit
open scoped Classical
variable {p : Piece} {pad cap fee : Nat} {c : p.A.Code pad cap} {w : p.D → Nat}

namespace Division
variable (C : Division p) (S : p.V → Prop)
theorem endpoints : QSettle.Covers (C.union S) (fun x : {v // C.visible S v} => x.val) :=
  ⟨fun e => ⟨⟨_,(C.all_visible _ _ _).mpr e.a⟩,rfl⟩,
    fun e => ⟨⟨_,(C.all_visible _ _ _).mpr e.b⟩,rfl⟩⟩

theorem count_all : p.G.vertices.count (C.visible S) ≤ p.G.vertices.count S + C.dimension := by
  have t : ∀ x, C.visible S x → x ∈ p.G.vertices.select S ++ C.positions.list.map C.image := by
    intro x h
    apply List.mem_append.mpr
    obtain q|q := h
    · exact .inl ((p.G.vertices.mem _ _).mpr q)
    · obtain ⟨i,y,e,o⟩ := q
      exact .inr (List.mem_map.mpr ⟨⟨i,y,o⟩,C.positions.all _,e⟩)
  have v := p.G.vertices.cover t
  rwa [List.length_append,p.G.vertices.len,List.length_map,C.positions.length] at v

end Division
end Planar.QPiece
