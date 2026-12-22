module
public import Reach.DegreeSum

@[expose] public section

/-! Distinct forest labels require at least that many nonisolated
vertices. The isolated elements of the common pool are harmless. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

variable [DecidableEq V]

abbrev member (L : List E) : PredV E := fun e => e ∈ L

theorem active_count (u : Universe U) (nd : L.Nodup) (a : Acyclic p (member L)) :
    L.length ≤ (U.filter (alive p L)).length := by
  classical
  obtain ⟨C,o,h,z⟩ := any_forest p L u
  have sub : L ⊆ names C := by
    intro e m
    apply Classical.byContradiction
    intro b
    apply a e m
    apply (z _ m).expand
    rintro x y ⟨f,t,k⟩
    exact .edge ⟨f,⟨h t,fun e => b (e ▸ t)⟩,k⟩
  have left := Same.smaller nd sub
  have same : (names C).length = (sites C).length := by simp [names,sites]
  rw [same] at left
  apply Nat.le_trans left
  apply Same.smaller (sites_unique o)
  intro v q
  obtain ⟨e,m,b⟩ := used_site o q
  exact List.mem_filter.mpr ⟨u.all _,decide_eq_true (deg_pos (h m) b)⟩

theorem high_count (u : Universe U) (nd : L.Nodup) (a : Acyclic p (member L)) :
    (U.filter (high p L)).length ≤ (U.filter (isLeaf p L)).length := by
  have t := tally U p L
  rw [degree_sum u] at t
  have := active_count u nd a
  omega

omit [DecidableEq V] in
theorem by_list {P : PredV V} {n : Nat} (l : U.Nodup)
    (b : Budget P n) (all : ∀ x, x ∈ U → P x) : U.length ≤ n := by
  classical
  obtain ⟨k,h,u⟩ := b
  exact Nat.le_trans (Same.smaller l (fun x m => u _ (all x m))) h

variable {A : PredV V} {k : Nat}

def near (p : Ends V E) (L : List E) (x : V) (e : E) :=
  e ∈ L ∧ meets p e x

omit [DecidableEq V] in
theorem neighborhood {F : Type} (l : Budget A k) (B : V → F → Prop) {n : Nat}
    (s : ∀ x, Budget (B x) n) :
    Budget (fun e => ∃ x, A x ∧ B x e) (k*n) := by
  obtain ⟨u,g,h⟩ := l
  exact (Budget.many u B (fun x _ => s x)).sub (Nat.mul_le_mul_right _ g)
    (fun _ ⟨x,t,a⟩ => ⟨x,h _ t,a⟩)

theorem near_budget (b : Cubic p L) (v : V) : Budget (near p L v) 3 :=
  ⟨star p v L,b v,fun _ w => (star_mem _ _ _ _).mpr w⟩

def other (p : Ends V E) (v : V) (e : E) :=
  if (p e).1 = v then (p e).2 else (p e).1

theorem other_ends (m : meets p e x) (l : meets p e y) (t : x ≠ y) : other p y e = x := by
  rcases m with rfl|rfl <;> rcases l with rfl|rfl <;>
    simp [other,t] at *

theorem adj_budget (b : Cubic p L) (v : V) :
    Budget (fun x => ∃ e, near p L v e ∧ meets p e x ∧ x ≠ v) 3 := by
  refine ⟨(star p v L).map (other p v),by rw [List.length_map]; exact b _,?_⟩
  rintro x ⟨e,u,h,k⟩
  exact List.mem_map.mpr ⟨_,(star_mem _ _ _ _).mpr u,other_ends h u.2 k⟩

end Reach.Pairs
