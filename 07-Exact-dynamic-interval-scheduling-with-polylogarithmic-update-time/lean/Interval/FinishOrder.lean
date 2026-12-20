module

public import Interval.MappedJobs

@[expose] public section

/-! Spatial routing uses (finish, handle). The occurrences of the same
token introduced by handle reuse all route to the same gap. -/
namespace Interval.Direct

open OrderedKeys (Token finish)

variable {τ : Domain}

def leftOf (x : Token τ) (i : Job τ.T) : Bool := decide (finish i < x)
def lower (x : Token τ) (p : Pool τ.T) := p.filter (leftOf x)
def upper (x : Token τ) (p : Pool τ.T) := p.filter fun i => !leftOf x i

def Distinct (p : Pool τ.T) := (p.map Job.key).Nodup

def InOrder (p : Pool τ.T) := p.Pairwise fun i j => finish i < finish j

def arrange (p : Pool τ.T) :=
  p.mergeSort fun i j => decide (finish i ≤ finish j)

variable {p q s : Pool τ.T} {i j : Job τ.T} {x y : Token τ} {X : Times τ}

theorem time_le (h : x ≤ y) : x.time ≤ y.time := fun bad => h (.inl bad)

theorem Distinct.perm (d : Distinct p) (perm : p.Perm q) : Distinct q :=
  (perm.map _).nodup d

theorem Distinct.sub (d : Distinct p) (sub : q.Sublist p) : Distinct q :=
  d.sublist (sub.map _)

theorem Distinct.parts (d : Distinct (p++q)) : Distinct p ∧ Distinct q ∧
    ∀ i ∈ p, ∀ j ∈ q, j.key ≠ i.key := by
  unfold Distinct at d
  rw [List.map_append, List.nodup_append] at d
  exact ⟨d.1, d.2.1, fun i ip j jq => Ne.symm
    (d.2.2 i.key (List.mem_map.mpr ⟨i, ip, rfl⟩)
      j.key (List.mem_map.mpr ⟨j, jq, rfl⟩))⟩

theorem arrange_perm (p : Pool τ.T) : (arrange p).Perm p := List.mergeSort_perm _ _

theorem arrange_order (d : Distinct p) : InOrder (arrange p) := by
  have keys := d.perm (arrange_perm p).symm
  unfold Distinct at keys
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at keys
  have ord : (arrange p).Pairwise (fun i j => finish i ≤ finish j) := by
    have h := List.sorted_mergeSort (le := fun i j => decide (finish i ≤ finish j))
      (by intro i j k; simp; exact Token.trans) (by intro i j; simp; exact Token.total _ _) p
    simpa [arrange] using h
  refine (pairwise_both ord keys).imp ?_
  intro i j pair
  rcases Token.case_le pair.1 with lt | eq
  · exact lt
  exact False.elim (pair.2 (congrArg Token.slot eq))

theorem InOrder.unique (hp : InOrder p) (hq : InOrder q) (perm : p.Perm q) : p = q := by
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
        exact Token.irrefl _ (Token.strict_trans (pf j jm) (qf i im)) |>.elim
      subst j
      exact congrArg (fun l => i :: l) (ih pt qt perm.cons_inv)

theorem InOrder.sorted (o : InOrder p) (seen : Seen X p) : Sorted (image X p) := by
  rw [Sorted, image, List.pairwise_map]
  exact o.imp_of_mem fun hi hj le => by
    rw [(seen _ hi).coords.2, (seen _ hj).coords.2]
    exact coord_le (seen _ hi).2 (time_le (Token.weak le))

theorem InOrder.parts (o : InOrder p) (x : Token τ) : lower x p ++ upper x p = p := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp o
    specialize ih tail
    by_cases h : finish i < x
    · unfold lower upper at *
      simp only [List.filter_cons, leftOf, h, decide_true, Bool.not_true,
        ↓reduceIte, List.cons_append] at ih ⊢
      exact congrArg (List.cons i) ih
    · have nil : lower x is = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        exact fun e => h (Token.strict_trans (first j hj) (of_decide_eq_true e))
      rw [nil, List.nil_append] at ih
      have no : leftOf x i = false := decide_eq_false h
      simp only [lower, upper, List.filter_cons, no, Bool.not_false] at nil ih ⊢
      simp [nil, ih]

theorem mem_lower : i ∈ lower x p ↔ i ∈ p ∧ finish i < x := by simp [lower,leftOf]
theorem mem_upper : i ∈ upper x p ↔ i ∈ p ∧ x ≤ finish i := by
  simp [upper, leftOf, Token.le_iff]

theorem parts_size (x : Token τ) (p : Pool τ.T) :
    (lower x p).length + (upper x p).length = p.length := by
  rw [← List.length_append]; exact (List.filter_append_perm (leftOf x) p).length_eq

theorem swap (g f : Job τ.T → Bool) (p : Pool τ.T) :
    (p.filter g).filter f = (p.filter f).filter g := by
  simp only [List.filter_filter]
  congr 1
  funext j
  exact Bool.and_comm _ _

theorem older_lower (x : Token τ) (p : Pool τ.T) (X : Times τ) (f : Fresh) :
    lower x (older X f p) = older X f (lower x p) := swap _ _ _
theorem older_upper (x : Token τ) (p : Pool τ.T) (X : Times τ) (f : Fresh) :
    upper x (older X f p) = older X f (upper x p) := swap _ _ _
theorem jobs_lower (x : Token τ) (p : Pool τ.T) (X : Times τ) (f : Fresh) :
    lower x (localJobs X f p) = localJobs X f (lower x p) := swap _ _ _
theorem jobs_upper (x : Token τ) (p : Pool τ.T) (X : Times τ) (f : Fresh) :
    upper x (localJobs X f p) = localJobs X f (upper x p) := swap _ _ _

theorem local_parts (o : InOrder p) (x : Token τ) (X : Times τ) (f : Fresh) :
    localJobs X f (lower x p) ++ localJobs X f (upper x p) = localJobs X f p := by
  rw [← jobs_lower, ← jobs_upper]
  exact InOrder.parts (o.filter _) _

theorem split_color (h : Distinct (s ++ q)) (perm : p.Perm (s ++ q)) (X : Times τ) :
    ∃ f, (localJobs X f p).Perm s ∧ (older X f p).Perm q := by
  let f : Fresh := fun j => decide (j.key ∈ s.map Job.key)
  let g := fun i => f (num X i)
  have take : ∀ i ∈ s, g i = true :=
    fun i m => by simp only [g, f, num_key]; exact decide_eq_true (List.mem_map.mpr ⟨i,m,rfl⟩)
  have skip : ∀ i ∈ q, g i = false := by
    intro i m
    simp only [g,f,num_key]
    apply decide_eq_false
    intro z
    obtain ⟨j, a, b⟩ := List.mem_map.mp z
    exact h.parts.2.2 _ a _ m b.symm
  refine ⟨f, ?_, ?_⟩
  · have v := perm.filter g
    rw [List.filter_append, List.filter_eq_self.mpr take, List.filter_eq_nil_iff.mpr
      (show ∀ i ∈ q, ¬g i = true from fun i m => by simp [skip _ m]), List.append_nil] at v
    exact v
  · have v := perm.filter (fun i => !g i)
    have l : s.filter (fun i => !g i) = [] :=
      List.filter_eq_nil_iff.mpr (fun i m => by simp [take _ m])
    have r : q.filter (fun i => !g i) = q :=
      List.filter_eq_self.mpr (fun i m => by simp [skip _ m])
    rw [List.filter_append, l, r, List.nil_append] at v
    exact v

end Interval.Direct
