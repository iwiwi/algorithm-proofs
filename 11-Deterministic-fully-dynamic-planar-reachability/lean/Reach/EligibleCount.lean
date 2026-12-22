module
public import Reach.ForestCounts

@[expose] public section

/-! A cover of the eligible edges pays for the whole subcubic
forest. This applies to the interior of a repair by including
the interior endpoints of all outgoing edges. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

variable [DecidableEq V] {s : PredV V} {k : Nat}

def protects (p : Ends V E) (L : List E) (s : PredV V) :=
  ∀ e, e ∈ L → deg p L (p e).1 + deg p L (p e).2 ≤ 4 → s (p e).1 ∨ s (p e).2

theorem leaf_budget (b : Cubic p L) (pays : protects p L s) (count : Budget s k) :
    Budget (fun x => deg p L x = 1) (4*k) := by
  have c := neighborhood count _ (adj_budget b)
  apply (count.union c).sub (by omega)
  intro x m
  by_cases z : s x
  · exact .inl z
  right
  obtain ⟨e,t,v⟩ := edge_at (Nat.lt_of_lt_of_eq Nat.zero_lt_one m.symm)
  have d (u : V) : deg p L u ≤ 3 := b u
  have g : deg p L (p e).1 + deg p L (p e).2 ≤ 4 := by
    have := d (p e).1
    have := d (p e).2
    rcases v with rfl|rfl <;> omega
  rcases pays e t g with l|h
  · exact ⟨_,l,e,⟨t,.inl rfl⟩,v,fun a => z (a.symm ▸ l)⟩
  exact ⟨_,h,e,⟨t,.inr rfl⟩,v,fun a => z (a.symm ▸ h)⟩

theorem high_budget (u : Universe U) (nd : L.Nodup) (a : Acyclic p (member L))
    (b : Cubic p L) (pays : protects p L s) (count : Budget s k) :
    Budget (fun x => 3 ≤ deg p L x) (4*k) := by
  have len : (U.filter (isLeaf p L)).length ≤ 4*k :=
    by_list (u.unique.filter _) (leaf_budget b pays count)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  exact ⟨_,Nat.le_trans (high_count u nd a) len,
    fun v h => List.mem_filter.mpr ⟨u.all v,decide_eq_true h⟩⟩

theorem cover_size (u : Universe U) (nd : L.Nodup) (a : Acyclic p (member L))
    (b : Cubic p L) (pays : protects p L s) (count : Budget s k) : L.length ≤ 15*k := by
  have h := high_budget u nd a b pays count
  have cost := neighborhood (count.union h) _ (near_budget b)
  refine Nat.le_trans (by_list nd cost ?_) (by omega)
  intro e m
  by_cases z : deg p L (p e).1 + deg p L (p e).2 ≤ 4
  · rcases pays e m z with l|v
    · exact ⟨_,.inl l,m,.inl rfl⟩
    exact ⟨_,.inl v,m,.inr rfl⟩
  have q : 3 ≤ deg p L (p e).1 ∨ 3 ≤ deg p L (p e).2 := by omega
  rcases q with l|v
  · exact ⟨_,.inr l,m,.inl rfl⟩
  exact ⟨_,.inr v,m,.inr rfl⟩

omit [DecidableEq V] in
theorem covered_count (h : Budget m k) (p : Ends V E) : Budget (covered p m) (2*k) := by
  have z (e : E) : Budget (meets p e) 2 := by
    refine ⟨[(p e).1,(p e).2],Nat.le_refl _,?_⟩
    rintro x (rfl|rfl) <;> simp
  exact (neighborhood h _ z).sub (by omega) (fun _ g => g)

theorem Maximal.protect (h : Maximal p (member L) (deg p L) m) : protects p L (covered p m) :=
  fun e a d => h.maximal e ⟨a,d⟩

theorem Maximal.shrink (u : Universe U) (nd : L.Nodup) (a : Acyclic p (member L))
    (b : Cubic p L) (h : Maximal p (member L) (deg p L) m) (n : Budget m k) :
    L.length ≤ 30*k :=
  Nat.le_trans (cover_size u nd a b h.protect (covered_count n p)) (by omega)

end Reach.Pairs
