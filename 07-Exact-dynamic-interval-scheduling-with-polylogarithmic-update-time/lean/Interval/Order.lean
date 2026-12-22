module

public import Interval.Handles

@[expose] public section

/-!
Ghost conversion between update order and end order. Sorting is used only in
specifications and proofs. No sort of the large stored prefix is executed.
-/
namespace Interval

def orderByEnd (d : Nat) (p : Pool) : Pool :=
  p.mergeSort (fun i j => decide (addr d i ≤ addr d j))

def FitsWord (d : Nat) (p : Pool) : Prop :=
  Unique p ∧ ∀ i ∈ p, i.key < 2^d ∧ i.r < 2^d

def height (d : Nat) := d+d

theorem order_perm (d : Nat) (p : Pool) : (orderByEnd d p).Perm p :=
  List.mergeSort_perm _ _

variable {d : Nat} {p q : Pool}

theorem FitsWord.perm (h : FitsWord d p) (m : p.Perm q) : FitsWord d q :=
  ⟨h.1.perm m, fun i hi => h.2 i (m.symm.subset hi)⟩

theorem FitsWord.sub (h : FitsWord d p) (m : q.Sublist p) : FitsWord d q :=
  ⟨h.1.sub m, fun i hi => h.2 i (m.subset hi)⟩

theorem word_of_valid {w : Params} (v : Valid w.n p) (b : Bounded w p) : FitsWord w.w p :=
  ⟨v.1, fun i hi => ⟨Nat.lt_of_lt_of_le (v.2.2 i hi) w.fits, b i hi⟩⟩

theorem addr_ne {i j : Job} (a : i.key < 2^d) (b : j.key < 2^d) (ne : i.key ≠ j.key) :
    addr d i ≠ addr d j := by
  intro e
  have eq : i.r = j.r := by rw [← limit_addr a, ← limit_addr b, e]
  unfold addr at e
  rw [eq] at e
  omega

theorem pairwise_both {α : Type} {R S : α → α → Prop} {l : List α}
    (p : l.Pairwise R) (q : l.Pairwise S) : l.Pairwise (fun a b => R a b ∧ S a b) := by
  induction l with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨pf, pt⟩ := List.pairwise_cons.mp p
    obtain ⟨qf, qt⟩ := List.pairwise_cons.mp q
    exact .cons (fun a ha => ⟨pf _ ha, qf _ ha⟩) (ih pt qt)

theorem ordered_zone (h : FitsWord d p) :
    Zone d 0 (height d) (orderByEnd d p) := by
  have v := h.perm (order_perm d p).symm
  have keys := v.1
  unfold Unique at keys
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at keys
  have sorted : (orderByEnd d p).Pairwise (fun i j => addr d i ≤ addr d j) := by
    have h := List.pairwise_mergeSort (le := fun i j => decide (addr d i ≤ addr d j))
      (by intro i j k; simp; omega) (by intro i j; simp; omega) p
    simpa [orderByEnd] using h
  refine ⟨by simp [height, Nat.pow_add], ?_, ?_⟩
  · refine (pairwise_both sorted keys).imp_of_mem ?_
    intro i j hi hj pair
    exact Nat.lt_of_le_of_ne pair.1 (addr_ne (v.2 i hi).1 (v.2 j hj).1 pair.2)
  · intro i hi
    obtain ⟨k, e⟩ := v.2 i hi
    refine ⟨k, Nat.zero_le _, ?_⟩
    rw [Nat.zero_add, height, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by
      change limit d (addr d i) < 2^d
      rw [limit_addr k]; exact e)

theorem Ordered.unique (hp : Ordered d p) (hq : Ordered d q) (perm : p.Perm q) :
    p = q := by
  induction p generalizing q with
  | nil => exact (List.perm_nil.mp perm.symm).symm
  | cons i is ih =>
    cases q with
    | nil => exact List.perm_nil.mp perm
    | cons j js =>
      obtain ⟨pf, pt⟩ := List.pairwise_cons.mp hp
      obtain ⟨qf, qt⟩ := List.pairwise_cons.mp hq
      have e : i = j := by
        have im := List.mem_cons.mp (perm.subset (List.mem_cons_self ..))
        have jm := List.mem_cons.mp (perm.symm.subset (List.mem_cons_self ..))
        rcases im with eq | im
        · exact eq
        rcases jm with eq | jm
        · exact eq.symm
        have := pf j jm
        have := qf i im
        omega
      subst j
      exact congrArg (fun l => i :: l) (ih pt qt perm.cons_inv)

theorem order_eq {s : Pool} (h : FitsWord d p) (e : s.Perm p) (o : Ordered d s) :
    orderByEnd d p = s := (ordered_zone h).order.unique o ((order_perm _ _).trans e.symm)

theorem Optimal.perm {x n : Nat} (h : Optimal p x n) (e : p.Perm q) :
    Optimal q x n := by
  obtain ⟨⟨ys, ⟨sy, fy⟩, len⟩, dom⟩ := h
  exact ⟨⟨ys, ⟨fun i hi => e.subset (sy i hi), fy⟩, len⟩,
    fun xs h => dom xs ⟨fun i hi => e.symm.subset (h.1 i hi), h.2⟩⟩

/-- Recolour a new prefix using the disjointness of live handles. -/
theorem split_fresh {xs : Pool} (u : Unique (xs ++ q)) (perm : p.Perm (xs ++ q)) :
    ∃ f : Fresh, (batchOf f p).Perm xs ∧ (baseOf f p).Perm q := by
  let f : Fresh := fun j => decide (j.key ∈ xs.map Job.key)
  have take : ∀ j ∈ xs, f j = true :=
    fun j hj => decide_eq_true (List.mem_map.mpr ⟨j, hj, rfl⟩)
  have skip : ∀ j ∈ q, f j = false := by
    intro j hj
    have no : j.key ∉ xs.map Job.key := by
      intro m
      obtain ⟨i, hi, e⟩ := List.mem_map.mp m
      exact u.parts.2.2 i hi j hj e.symm
    exact decide_eq_false no
  refine ⟨f, ?_, ?_⟩
  · have h := perm.filter f
    rw [List.filter_append, List.filter_eq_self.mpr take, List.filter_eq_nil_iff.mpr
      (show ∀ j ∈ q, ¬f j = true from fun j hj => by simp [skip _ hj]), List.append_nil] at h
    exact h
  · have h := perm.filter (fun j => !f j)
    have l : xs.filter (fun j => !f j) = [] :=
      List.filter_eq_nil_iff.mpr (fun j hj => by simp [take _ hj])
    have r : q.filter (fun j => !f j) = q :=
      List.filter_eq_self.mpr (fun j hj => by simp [skip _ hj])
    rw [List.filter_append, l, r, List.nil_append] at h
    exact h

end Interval
