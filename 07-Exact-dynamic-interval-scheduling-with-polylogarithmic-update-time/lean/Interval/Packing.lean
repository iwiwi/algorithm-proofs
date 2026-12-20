module

public import Interval.Order
public import Interval.Resources

@[expose] public section

/-!
Relate the formal execution-order optimum to the unordered pairwise-disjoint
specification. All keys in the parameter range are possible handles.
-/
namespace Interval

section
variable {α : Type} [LT α] [LE α]

def Compatible (i j : Job α) : Prop := i.r ≤ j.l ∨ j.r ≤ i.l

def Independent (s x : Pool α) : Prop := x ⊆ s ∧ x.Pairwise Compatible

def MaximumPacking (s : Pool α) (k : Nat) : Prop :=
  (∃ x, Independent s x ∧ x.length = k) ∧
  ∀ x, Independent s x → x.length ≤ k

theorem MaximumPacking.perm {p q : Pool α} {k : Nat}
    (h : MaximumPacking p k) (e : p.Perm q) : MaximumPacking q k := by
  obtain ⟨⟨ys, ⟨sy, fy⟩, len⟩, dom⟩ := h
  exact ⟨⟨ys, ⟨fun {_} hi => e.subset (sy hi), fy⟩, len⟩,
    fun xs h => dom xs ⟨fun {_} hi => e.symm.subset (h.1 hi), h.2⟩⟩

end

theorem compat_iff_no_common_point (i j : Job) :
    Compatible i j ↔ ¬ ∃ t, i.l ≤ t ∧ t < i.r ∧ j.l ≤ t ∧ t < j.r := by
  unfold Compatible
  constructor
  · intro h
    rintro ⟨_, _, _, _, _⟩
    omega
  · intro h
    have := i.pos
    have := j.pos
    by_cases sep : i.r ≤ j.l ∨ j.r ≤ i.l
    · exact sep
    exact False.elim (h ⟨max i.l j.l, by omega, by omega, by omega, by omega⟩)

theorem ordered_fits {s : Pool} {x : Nat} (pair : s.Pairwise (fun i j => i.r ≤ j.l))
    (start : ∀ i ∈ s, x ≤ i.l) : Fits x s := by
  induction s generalizing x with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp pair
    exact ⟨start i (by simp), ih tail first⟩

theorem Feasible.independent {s x : Pool} (h : Feasible s 0 x) : Independent s x :=
  ⟨fun _ m => h.1 _ m, h.2.ordered.imp fun rel => Or.inl rel⟩

theorem Independent.feasible_order {s x : Pool} (h : Independent s x) :
    ∃ y, Feasible s 0 y ∧ y.length = x.length := by
  let rel := fun i j : Job => decide (i.r ≤ j.r)
  let y := x.mergeSort rel
  have perm : y.Perm x := List.mergeSort_perm _ _
  have pw : y.Pairwise Compatible :=
    perm.symm.pairwise h.2 fun p => Or.symm p
  have ord : y.Pairwise (fun i j => i.r ≤ j.r) := by
    have := List.sorted_mergeSort (le := rel) (by intros; simp [rel] at *; omega)
      (by intros; simp [rel]; omega) x
    simpa [rel, y] using this
  refine ⟨y, ⟨fun i m => h.1 (perm.subset m), ordered_fits ?_ (fun _ _ => Nat.zero_le _)⟩,
    perm.length_eq⟩
  apply (pairwise_both pw ord).imp
  intro i j hij
  have := i.pos
  unfold Compatible at hij
  omega

theorem packing_iff {s : Pool} {k : Nat} : Optimal s 0 k ↔ MaximumPacking s k := by
  constructor
  · rintro ⟨⟨x, ok, e⟩, upper⟩
    refine ⟨⟨x, ok.independent, e⟩, ?_⟩
    intro z good
    obtain ⟨y, hy, he⟩ := good.feasible_order
    exact he ▸ upper y hy
  · rintro ⟨⟨x, ok, e⟩, upper⟩
    obtain ⟨y, hy, he⟩ := ok.feasible_order
    exact ⟨⟨y, hy, he.trans e⟩, fun z good => upper z good.independent⟩

theorem subset_size {xs ys : List Nat} (h : xs.Nodup) (s : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp (s (List.mem_cons_self ..))
    obtain ⟨na, nd⟩ := List.nodup_cons.mp h
    have m : as ⊆ p ++ q := by
      intro i mem
      have hit := s (List.mem_cons_of_mem _ mem)
      rcases List.mem_append.mp hit with l | r
      · exact List.mem_append.mpr (.inl l)
      rcases List.mem_cons.mp r with rfl | mr
      · contradiction
      · exact List.mem_append.mpr (.inr mr)
    have := ih nd m
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

theorem handle_available {α : Type} [LT α] {s : Pool α} {n : Nat} (space : s.length < n) :
    ∃ k, k < n ∧ k ∉ s.map Job.key := by
  apply Classical.byContradiction
  intro no
  have sub : List.range n ⊆ s.map Job.key := by
    intro k m
    apply Classical.byContradiction
    exact fun absent => no ⟨k, List.mem_range.mp m, absent⟩
  have := subset_size List.nodup_range sub
  simp only [List.length_range, List.length_map] at this
  omega

end Interval
