module
public import Planar.QGram
public import Planar.Columns

@[expose] public section
namespace Planar.QOrder
open Planar.QCircuit
open scoped Classical
variable {V U : Type} {m g n x : Nat}

theorem nodup_image {L : List V} {f : V → U} (u : L.Nodup)
    (e : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp u)
  intro x y h k ne he
  exact ne (e x h y k he)
end Planar.QOrder
