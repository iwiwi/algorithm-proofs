module
public import Reach.RAMResult

@[expose] public section

/-! Model audit. An elimination forest with k nonloop edges has at least k+1 different vertices with nonzero incidence when k is positive. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}

variable [DecidableEq V]
def used (p : Ends V E) (A : List E) (x : V) :=
  ∃ e ∈ A, column p e x = true

theorem touched (h : column p e x = true) : meets p e x := by
  simp only [meets]
  by_cases t : x = (p e).1
  · exact .inl t
  exact .inr (Classical.byContradiction (fun u => by simp [column,plus,unit,t,u] at h))

theorem endpoints (h : column p e x = true) :
    (p e).1 ≠ (p e).2 ∧ column p e (p e).1 = true ∧ column p e (p e).2 = true := by
  have n : (p e).1 ≠ (p e).2 := by
    intro m; simp [column,m,plus_self,zero] at h
  simp [n,Ne.symm n,column,plus,unit]

theorem forest_locations {M : Choices V E} (h : Order p M) (s : names M ≠ []) :
    ∃ D : List V, D.Nodup ∧ D.length = (names M).length + 1 ∧ ∀ x ∈ D, used p (names M) x := by
  induction h with
  | nil => exact (s rfl).elim
  | @cons e v M fresh hit miss t ih =>
    by_cases e0 : names M = []
    · obtain ⟨ne,m,n⟩ := endpoints hit
      refine ⟨[(p e).1,(p e).2],by simp [ne],by simp [names_cons,e0],?_⟩
      intro x l
      rcases List.mem_cons.mp l with rfl|l
      · exact ⟨e,.head _,m⟩
      cases List.mem_singleton.mp l; exact ⟨e,.head _,n⟩
    obtain ⟨D,nd,k,d⟩ := ih e0
    have out : v ∉ D := by
      intro m
      obtain ⟨a,h,z⟩ := d v m
      exact miss a h (touched z)
    refine ⟨v::D,List.nodup_cons.mpr ⟨out,nd⟩,by simp [names_cons,k],?_⟩
    intro x u
    rcases List.mem_cons.mp u with rfl|l
    · exact ⟨e,.head _,hit⟩
    obtain ⟨a,h,z⟩ := d x l
    exact ⟨a,.tail _ h,z⟩

theorem forest_limit {M : Choices V E} (h : Order p M) (u : Universe U) :
    (names M).length + 1 ≤ U.length := by
  by_cases s : names M = []
  · obtain ⟨x,m⟩ := u.root
    rw [s]; exact List.length_pos_of_mem m
  obtain ⟨D,t,k,_⟩ := forest_locations h s
  rw [←k]; exact Same.smaller t (fun x _ => u.all x)

end Reach.Planarity
