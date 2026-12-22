module
public import Reach.ChosenForest

@[expose] public section

/-! Charge one horizontal label per nonroot in the chosen residue. Root labels are never included. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {f prev : V → V} {tag : V → E} {T : Options} {A : DF.State} {D : Tree Nat}
  {G : Items} {l : V → Nat}

noncomputable def reserve (W : List V) (f : V → V) (tag : V → E) :=
  open Classical in (W.filter fun x => decide (outside f x)).map tag

theorem reserve_iff (q : Universe W) : e ∈ reserve W f tag ↔ assigned (outside f) tag e := by
  simp [reserve,assigned,q.all]

namespace Parents
variable (a : Parents d (Flux.selected d L l R i) v f prev tag A G)
include a

theorem price (w : Universe W) : (reserve W f tag).length ≤ (bucket W l R i).length := by
  classical
  rw [reserve,List.length_map]
  apply Same.smaller (w.unique.sublist List.filter_sublist)
  intro x m
  obtain ⟨p,j,_⟩ := a.selected x (of_decide_eq_true (List.mem_filter.mp m).2)
  exact List.mem_filter.mpr ⟨w.all _,decide_eq_true (selection.mp ⟨_,p,j⟩).2.1⟩

theorem good (w : Universe W) :
    Free.Good d L (reserve W f tag) (fun _ => False) (assigned (outside f) tag) f := by
  refine ⟨fun _ t => t.elim,?_,?_,?_,?_⟩
  · rintro e ⟨x,h,rfl⟩
    exact ⟨(List.mem_filter.mp (a.selected x h).1).1,(reserve_iff w).mpr ⟨_,h,rfl⟩,id⟩
  · rintro e (p|⟨x,h,rfl⟩)
    · exact p.elim
    exact a.reps.same _ _ ⟨_,(a.selected x h).1,.inl rfl⟩
  · intro c m x y t
    have v := a.equal c (fun x b => m _ (.inr ⟨x,b,rfl⟩))
    rw [v x,v y,t]
  rintro e ⟨x,h,rfl⟩
  refine ⟨paint v A x,a.cut h,fun _ p => p.elim,?_⟩
  rintro e ⟨y,k,rfl⟩ ne
  exact a.other k (fun eq => ne (congrArg tag eq))

end Parents

end Reach.Cotree
