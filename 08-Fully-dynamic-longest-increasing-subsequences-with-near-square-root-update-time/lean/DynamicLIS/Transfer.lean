module

public import DynamicLIS.Monge

@[expose] public section

/-!
Exact chain composition at a position boundary. The empty right fragment
is essential, in particular for a cut inside a gap of the block alphabet.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

theorem above_sub {z w : List α} {p : Cut α} (h : z.Sublist w)
    (hz : ∀ x ∈ z, ¬p.test x = true) : z.Sublist (above p w) := by
  have e : z.filter (fun x => !p.test x) = z := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp [hz x hx]
  have h' := h.filter (fun x => !p.test x)
  rw [e] at h'
  exact h'

theorem Chain.split {t w z : List α} {p : Cut α} (h : Chain (t ++ w) p z) :
    ∃ a b, z = a ++ b ∧ Chain t p a ∧ Chain w p b ∧ ∀ x ∈ a, ∀ y ∈ b, x < y := by
  obtain ⟨a,b,rfl,ha,hb⟩ := List.sublist_append_iff.mp h.sub
  obtain ⟨ia,ib,hx⟩ := List.pairwise_append.mp h.inc
  exact ⟨a,b,rfl,⟨ha,ia,fun x h' => h.cap x (List.mem_append_left _ h')⟩,
    ⟨hb,ib,fun y h' => h.cap y (List.mem_append_right _ h')⟩,hx⟩

theorem Chain.combine {t w a b : List α} {p : Cut α} {x : α}
    (ha : Chain t (.lt x) a) (hb : Chain (above (.lt x) w) p b)
    (hp : p.test x) : Chain (t ++ w) p (a ++ b) := by
  refine ⟨ha.sub.append (hb.sub.trans List.filter_sublist),
    List.pairwise_append.mpr ⟨ha.inc, hb.inc, ?_⟩, ?_⟩
  · intro i hi j hj
    have h₁ := (Cut.lt_test _ _).mp (ha.cap _ hi)
    have h₂ := (mem_above.mp (hb.sub.subset hj)).2
    exact Std.lt_of_lt_of_le h₁ (Std.not_lt.mp fun h => h₂ ((Cut.lt_test _ _).mpr h))
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact p.down ((Cut.lt_test _ _).mp (ha.cap _ h)) hp
    · exact hb.cap _ h

theorem Chain.floor {w z : List α} {p : Cut α} {x : α}
    (h : Chain w p (x::z)) : Chain (above (.lt x) w) p (x::z) := by
  refine ⟨above_sub h.sub ?_,h.inc,h.cap⟩
  intro a ha
  rw [Cut.lt_test]
  rcases List.mem_cons.mp ha with rfl|ha
  · exact irref _
  · exact Std.not_lt.mpr (Std.le_of_lt ((List.pairwise_cons.mp h.inc).1 _ ha))

/-- Score of using the row with least allowed key x. -/
def score (t w : List α) (y x : α) : Nat :=
  if x ≤ y then rank t (.lt x) + rank (row w x) (.le y) else 0

theorem score_le {t : List α} (ht : Sorted t) (w : List α) (y x : α) :
    score t w y x ≤ rank (run t w) (.le y) := by
  unfold score
  split
  · rename_i h
    obtain ⟨a,ha,la⟩ := (best_sorted ht (.lt x)).1
    obtain ⟨b,hb,lb⟩ := (best_tails (above (.lt x) w) (.le y)).1
    have := (run_best ht w (.le y)).2 _ (ha.combine hb ((Cut.le_test _ _).mpr h))
    rw [List.length_append,la,lb] at this
    exact this
  · exact Nat.zero_le _

theorem baseline_le {t : List α} (ht : Sorted t) (w : List α) (p : Cut α) :
    rank t p ≤ rank (run t w) p := by
  obtain ⟨a,ha,la⟩ := (best_sorted ht p).1
  rw [← la]
  exact (run_best ht w p).2 _ (ha.weaken _)

theorem transfer_upper {t : List α} (ht : Sorted t) (w : List α) (y : α) :
    rank (run t w) (.le y) ≤ rank t (.le y) ∨
    ∃ x ∈ w, rank (run t w) (.le y) ≤ score t w y x := by
  obtain ⟨z,hz,hl⟩ := (run_best ht w (.le y)).1
  obtain ⟨a,b,rfl,ha,hb,hx⟩ := hz.split
  rw [List.length_append] at hl
  cases b with
  | nil =>
    have := (best_sorted ht _).2 _ ha
    simp at hl
    exact .inl (by omega)
  | cons x s =>
    have hxy := (Cut.le_test _ _).mp (hb.cap x (by simp))
    refine .inr ⟨x,hb.sub.subset (by simp),?_⟩
    have hac : Chain t (.lt x) a := ⟨ha.sub,ha.inc,fun i hi =>
      (Cut.lt_test _ _).mpr (hx _ hi x (by simp))⟩
    have h₁ := (best_sorted ht _).2 _ hac
    have h₂ := (best_tails _ _).2 _ hb.floor
    rw [score,ite_eq_left hxy]
    rw [← hl]
    exact Nat.add_le_add h₁ h₂

/-- A generic maximum, including a zero option. -/
def Maximizes (f : α → Nat) (K : List α) (v : Nat) : Prop :=
  (∀ x ∈ K, f x ≤ v) ∧ (v = 0 ∨ ∃ x ∈ K, f x = v)

theorem Maximizes.unique {K : List α} {f : α → Nat} {v z : Nat}
    (h : Maximizes f K v) (g : Maximizes f K z) : v = z := by
  apply Nat.le_antisymm
  · rcases h.2 with rfl|⟨a,ha,hf⟩
    · exact Nat.zero_le _
    · exact hf ▸ g.1 a ha
  · rcases g.2 with rfl|⟨a,ha,hf⟩
    · exact Nat.zero_le _
    · exact hf ▸ h.1 a ha

theorem Maximizes.append {k l : List α} {f : α → Nat} {v z : Nat}
    (h : Maximizes f k v) (g : Maximizes f l z) :
    Maximizes f (k ++ l) (max v z) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with hx|hx
    · have := h.1 _ hx
      omega
    · have := g.1 _ hx
      omega
  · by_cases he : z ≤ v
    · rw [Nat.max_eq_left he]
      exact h.2.imp_right fun ⟨a,ha,hf⟩ => ⟨a,List.mem_append_left _ ha,hf⟩
    · rw [Nat.max_eq_right (by omega)]
      exact g.2.imp_right fun ⟨a,ha,hf⟩ => ⟨a,List.mem_append_right _ ha,hf⟩

theorem transfer {t w K : List α} {y : α} {v : Nat} (ht : Sorted t)
    (hk : w ⊆ K) (hv : Maximizes (score t w y) K v) :
    max (rank t (.le y)) v = rank (run t w) (.le y) := by
  apply Nat.le_antisymm
  · refine Nat.max_le.mpr ⟨baseline_le ht w _,?_⟩
    rcases hv.2 with rfl|⟨x,_,hx⟩
    · exact Nat.zero_le _
    · exact hx ▸ score_le ht w y x
  · rcases transfer_upper ht w y with h|⟨x,hx,h⟩
    · omega
    · have := hv.1 _ (hk hx)
      omega

theorem score_cross {x y a b : α} (hxy : x < y) (hya : y ≤ a) (hab : a ≤ b)
    (t w : List α) (h : score t w a x ≤ score t w a y) :
    score t w b x ≤ score t w b y := by
  have hxa := Std.le_trans (Std.le_of_lt hxy) hya
  simp only [score, ite_eq_left hxa, ite_eq_left hya, ite_eq_left (Std.le_trans hxa hab),
    ite_eq_left (Std.le_trans hya hab)] at *
  have := row_monge hxy hya hab w
  omega

end DynamicLIS
