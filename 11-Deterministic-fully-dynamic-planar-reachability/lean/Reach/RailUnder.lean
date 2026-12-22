module
public import Reach.RailWrite

@[expose] public section

/-! Local grouping restores the input order before regrouping. Thus a child has literally the same contour origin as when processed separately. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def under (v : V → Nat) (N M : Tree Nat) :=
  ∀ x y, partId v M x = partId v M y → partId v N x = partId v N y

def down (R : Foil.Sheet) (M : Tree Nat) := nodes R.reverse M

theorem down_iff {R : Foil.Sheet} (c : Class p r u v j N i R) (e : Bracket.covers p) :
    k ∈ down R M ↔ ∃ x, partId v N x = i ∧ partId v M x = k := by
  rw [down,nodes,mem_keys]
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨l,h⟩ := (in_group _).mp (bucket_mem.mpr m)
    obtain ⟨w,p,rfl⟩ := (c t).mp (List.mem_reverse.mp l)
    exact ⟨_,p,h⟩
  rintro ⟨x,l,rfl⟩
  obtain ⟨w,rfl⟩ := e x
  exact ⟨_,bucket_mem.mp ((in_group _).mpr ⟨List.mem_reverse.mpr
    ((c _).mpr ⟨w,l,rfl⟩),rfl⟩)⟩

theorem group_filter (S N i) :
    groupOf S N i = (S.filter (fun t => decide (fromId N t = i))).reverse := by
  simp [groupOf,bucket_group,outgoing,assign,List.filter_map,List.map_map,Function.comp_def]

theorem subgroup (g : Foil.Table p r u v j S) (h : under v N M)
    (l : partId v N x = i) (m : partId v M x = k) :
    groupOf (groupOf S N i).reverse M k = groupOf S M k := by
  rw [group_filter,group_filter,group_filter,List.reverse_reverse,List.filter_filter]
  apply congrArg List.reverse; apply List.filter_congr
  intro t a
  obtain ⟨w,rfl⟩ := (g.rows t).mp a
  rw [Bool.and_comm]
  change (decide (partId v N (site p w) = i) && decide (partId v M (site p w) = k)) = _
  by_cases e : partId v M (site p w) = k
  · rw [decide_eq_true ((h _ _ (e.trans m.symm)).trans l),Bool.true_and]
    rfl
  change _ = decide (partId v M (site p w) = k)
  simp [e]

variable [DecidableEq V] {R : Foil.Sheet}

theorem coarser (h : Tower p r u v j S T H U) (k : Nat) :
    under v (layer S T k) (layer S T (k-1)) := by
  cases k
  · exact fun _ _ t => t
  exact fun _ _ t => h.coarser t

end Reach.Rails
