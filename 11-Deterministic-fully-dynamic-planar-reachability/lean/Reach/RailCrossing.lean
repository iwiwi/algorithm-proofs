module
public import Reach.RailPins

@[expose] public section

/-! Linear volume at initialization. At a repair all issued directions arise from the two previous cuts or a single star. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

theorem cost_cards (S T k i) :
    (record S T k i).2.1.length ≤ 2*(localRows S T k i).length := by
  simp only [record,plan,List.length_map]
  exact strip_bound ..

theorem crossing (N M : Tree Nat) (C : Foil.Sheet) :
    (strips N M false C).length ≤ (rim M C).length := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons t l ih =>
    simp only [strips,rim,List.flatMap_cons,List.length_append,pieces] at *
    cases e : matchAt N t <;> cases d : matchAt M t <;>
      simp [d] at * <;> omega

theorem rows_parent [DecidableEq V] {n : Nat} (g : Foil.Table p r u v j S)
    (h : Tower p r u v j S T H U) (m : n ∈ depend S T k i) :
    localRows S T (k-1) n ⊆ localRows S T k i := by
  intro t d
  obtain ⟨w,b,rfl⟩ := (local_spec g _).mp d
  obtain ⟨y,l,r⟩ := (down_iff (grouped g _ _) h.complete).mp m
  exact (local_spec g _).mpr ⟨w,((coarser h k) _ _ (b.trans r.symm)).trans l,rfl⟩

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem mass_parent (nd : S.Nodup) (m : n ∈ depend S T k i) :
    mass S T (k-1) n ≤ mass S T k i := by
  apply Same.smaller ((local_nd nd ..).filter _)
  intro t d
  obtain ⟨l,r⟩ := List.mem_filter.mp d
  exact List.mem_filter.mpr ⟨rows_parent g.tower.table g.tower m l,r⟩

theorem len_parent (nd : S.Nodup) (m : n ∈ depend S T k i) :
    (localRows S T (k-1) n).length ≤ (localRows S T k i).length :=
  Same.smaller (local_nd nd ..) (rows_parent g.tower.table g.tower m)

theorem own_charge (nd : S.Nodup) (m : i ∈ nodes S (here S T k)) {w : Nat}
    (h : ∀ x ∈ children S T k i, (fringe S T (k-1) x).length ≤ w) :
    (record S T k i).2.1.length ≤ 12 + 2*w := by
  by_cases q : k = 0
  · subst k; have := g.leaf_size nd m
    have := cost_cards S T 0 i; omega
  simp only [record,plan,List.length_map,decide_eq_false q]
  let f := fringe S T (k-1)
  apply Nat.le_trans (crossing ..)
  have z := Contours.flat_bound (children S T k i) f w h
  have l := Nat.mul_le_mul_left w (few_children (g.two m))
  refine Nat.le_trans (Same.smaller (r:=(children S T k i).flatMap f)
    ((local_nd nd ..).filter _) ?_) (by rw [Nat.mul_comm 2]; omega)
  intro t d
  obtain ⟨a,u⟩ := List.mem_filter.mp d
  obtain ⟨x,b,rfl⟩ := (local_spec g.tower.table _).mp a
  refine List.mem_flatMap.mpr ⟨idAt v S T (k-1) (site p x),?_,?_⟩
  · rw [children,ite_eq_right q]; exact g.depends.mpr ⟨_,b,rfl⟩
  exact List.mem_filter.mpr ⟨(local_spec g.tower.table _).mpr ⟨_,rfl,rfl⟩,u⟩
end Base

end Reach.Rails
