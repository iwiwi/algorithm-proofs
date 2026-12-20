module

public import DynamicLIS.Static

@[expose] public section

/-!
A dynamic envelope retains just one switch per internal node. Offsets
are read on demand at the selected leaf from the current incoming set.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def evalTree (t : List α) (y : α) : DTree α → Paid Nat
  | .nil => .unit 0
  | .tip x u => .unit (if x ≤ y then rank t (.lt x) + rank u (.le y) else 0)
  | .fork _ l r c =>
    if triggered c y then (evalTree t y r).map id else (evalTree t y l).map id

def outRank (t : List α) (s : DTree α) (y : α) : Paid Nat :=
  (evalTree t y s).map (max (rank t (.le y)))

theorem evalTree_work (t : List α) (y : α) (s : DTree α) :
    (evalTree t y s).work ≤ s.depth + 1 := by
  induction s with
  | nil | tip => exact Nat.le_refl _
  | fork z l r c il ir =>
    rw [evalTree,Tree.depth]
    split <;> simp only [Paid.map] <;> omega

theorem outRank_work (t : List α) (s : DTree α) (y : α) :
    (outRank t s y).work ≤ s.depth + 2 :=
  Nat.succ_le_succ (evalTree_work t y s)

def Dominates (w t l r : List α) (y : α) : Prop :=
  ∀ x ∈ l, x ≤ y → ∃ z ∈ r, z ≤ y ∧ score t w y x ≤ score t w y z

/-- Only comparisons between *eligible* rows appear in this invariant.
    This makes invariance under uniform shifts literal. -/
def Switch (w t l r : List α) (c : Option α) : Prop :=
  ∀ y, if triggered c y then Dominates w t l r y else Dominates w t r l y

inductive Valid (w t : List α) : DTree α → Prop where
  | nil : Valid w t .nil
  | tip {x} (hx : x ∈ w) : Valid w t (.tip x (row w x))
  | fork {z l r c} (p : Pivot z l.keys r.keys) (hl : Valid w t l) (hr : Valid w t r)
      (ok : Switch w t l.keys r.keys c) : Valid w t (.fork z l r c)

theorem Valid.subset {w t : List α} {s : DTree α} (h : Valid w t s) : s.keys ⊆ w := by
  induction h with
  | nil => simp [Tree.keys]
  | tip hx => simp [Tree.keys,hx]
  | fork _ _ _ _ il ir =>
    rw [Tree.keys]
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => il h) (fun h => ir h)

theorem Valid.sorted {w t : List α} {s : DTree α} (h : Valid w t s) : Sorted s.keys := by
  induction h with
  | nil => exact .nil
  | tip => simp [Tree.keys,Sorted]
  | fork p _ _ _ il ir => exact List.pairwise_append.mpr ⟨il,ir,p.sep⟩

theorem Dominates.le {w t l r : List α} {y : α} {a b : Nat} (d : Dominates w t l r y)
    (hl : Maximizes (score t w y) l a) (hr : Maximizes (score t w y) r b) : a ≤ b := by
  rcases hl.2 with rfl|⟨x,hx,h⟩
  · exact Nat.zero_le _
  · rw [← h]
    rcases casesLE x y with hxy|hyx
    · obtain ⟨z,hz,_,he⟩ := d x hx hxy
      exact Nat.le_trans he (hr.1 z hz)
    · have hn := (Std.LawfulOrderLT.lt_iff _ _).mp hyx
      rw [score,ite_eq_right hn.2]
      exact Nat.zero_le _

theorem Valid.eval {w t : List α} {s : DTree α} (h : Valid w t s) (y : α) :
    Maximizes (score t w y) s.keys (evalTree t y s).val := by
  induction h with
  | nil => simp [Maximizes,Tree.keys,evalTree,Paid.unit]
  | @tip x hx =>
    refine ⟨?_,.inr ⟨x,by simp [Tree.keys],rfl⟩⟩
    intro z hz
    have he := List.mem_singleton.mp hz
    subst z
    exact Nat.le_refl _
  | @fork z l r c p hl hr ok il ir =>
    rw [Tree.keys,evalTree]
    specialize ok y
    have h' := il.append ir
    split
    · rename_i hy
      rw [ite_eq_left hy] at ok
      rw [Nat.max_eq_right (Dominates.le ok il ir)] at h'
      exact h'
    · rename_i hy
      rw [ite_eq_right hy] at ok
      rw [Nat.max_eq_left (Dominates.le ok ir il)] at h'
      exact h'

theorem Valid.rank {w t : List α} {s : DTree α} (h : Valid w t s) (ht : Sorted t)
    (hk : w ⊆ s.keys) (y : α) :
    (outRank t s y).val = DynamicLIS.rank (run t w) (.le y) :=
  transfer ht hk (h.eval y)

theorem score_pos {w : List α} {x y : α} (hx : x ∈ w) (h : x ≤ y) (t : List α) :
    0 < score t w y x := by
  have hm : x ∈ above (.lt x) w :=
    mem_above.mpr ⟨hx,fun ht => irref x ((Cut.lt_test _ _).mp ht)⟩
  obtain ⟨u,v,he⟩ := List.mem_iff_append.mp hm
  have hs : [x].Sublist (above (.lt x) w) := by
    rw [he]
    exact ((List.nil_sublist v).cons_cons x).trans (List.sublist_append_right _ _)
  have hc : Chain (above (.lt x) w) (.le y) [x] := ⟨hs,by simp [Sorted], by simp [h]⟩
  have hl : 1 ≤ rank (row w x) (.le y) := (best_tails _ _).2 _ hc
  rw [score,ite_eq_left h]
  omega

theorem active_of_pos {x y : α} {t w : List α} (h : 0 < score t w y x) : x ≤ y := by
  rw [score] at h
  split at h
  · assumption
  · omega

theorem dominates_of_le {w t l r : List α} {y : α} {a b : Nat} (hs : l ⊆ w)
    (hl : Maximizes (score t w y) l a) (hr : Maximizes (score t w y) r b)
    (hab : a ≤ b) : Dominates w t l r y := by
  intro x hx he
  have hp := score_pos (hs hx) he t
  have ha := hl.1 _ hx
  rcases hr.2 with rfl|⟨z,hz,hv⟩
  · omega
  · exact ⟨z,hz,active_of_pos (by omega : 0 < score t w y z),by omega⟩

theorem score_strict {x z a b : α} (hxz : x < z) (hza : z ≤ a) (hab : a ≤ b)
    (t w : List α) (h : score t w a x < score t w a z) :
    score t w b x < score t w b z := by
  have hxa := Std.le_trans (Std.le_of_lt hxz) hza
  simp only [score, ite_eq_left hxa, ite_eq_left hza, ite_eq_left (Std.le_trans hxa hab),
    ite_eq_left (Std.le_trans hza hab)] at *
  have := row_monge hxz hza hab w
  omega

theorem score_mono {x a b : α} (hab : a ≤ b) (t w : List α) :
    score t w a x ≤ score t w b x := by
  rw [score]
  split
  · rename_i hxa
    rw [score,ite_eq_left (Std.le_trans hxa hab)]
    exact Nat.add_le_add_left (rank_le_mono hab _) _
  · exact Nat.zero_le _

def wins (t : List α) (l r : DTree α) (y : α) : Paid Bool :=
  let a := evalTree t y l
  let b := evalTree t y r
  ⟨decide (a.val < b.val),a.work + b.work + 1⟩

@[simp] theorem wins_iff {t : List α} {l r : DTree α} {y : α} :
    (wins t l r y).val = true ↔ (evalTree t y l).val < (evalTree t y r).val :=
  decide_eq_true_iff

theorem wins_rising {w t : List α} {l r : DTree α} (hl : Valid w t l) (hr : Valid w t r)
    (hs : Sep l.keys r.keys) : Rising (wins t l r) := by
  intro a b hab ha
  rw [wins_iff] at ha ⊢
  rcases (hr.eval a).2 with hz|⟨z,hz,he⟩
  · omega
  · have hza := active_of_pos (by omega : 0 < score t w a z)
    have hz' := (hr.eval b).1 _ hz
    rcases (hl.eval b).2 with he'|⟨x,hx,he'⟩
    · have := score_mono (x := z) hab t w
      omega
    · have hx' := (hl.eval a).1 _ hx
      have := score_strict (hs x hx z hz) hza hab t w (by omega)
      omega

theorem wins_witness {w t k : List α} {l r : DTree α} (hl : Valid w t l) (hr : Valid w t r)
    (hk : w ⊆ k) (y : α) (hy : (wins t l r y).val) :
    ∃ x ∈ k, x ≤ y ∧ (wins t l r x).val := by
  rw [wins_iff] at hy
  rcases (hr.eval y).2 with he|⟨z,hz,he⟩
  · omega
  · have hzy := active_of_pos (by omega : 0 < score t w y z)
    obtain ⟨x,hx,hp,hfloor⟩ :=
      cut_floor (k := k) (p := .le y) ⟨z,hk (hr.subset hz),(Cut.le_test _ _).mpr hzy⟩
    have hxy := (Cut.le_test _ _).mp hp
    refine ⟨x,hx,hxy,wins_iff.mpr ?_⟩
    have hzx := hfloor _ (hk (hr.subset hz)) ((Cut.le_test _ _).mpr hzy)
    have hscore : score t w x z = score t w y z := by
      rw [score,ite_eq_left hzx,score,ite_eq_left hzy]
      have hrow : rank (row w z) (.le y) = rank (row w z) (.le x) :=
        rank_floor hp fun a ha => hfloor a (hk (profile_mem ha).1)
      rw [hrow]
    have h₁ := (hr.eval x).1 z hz
    rcases (hl.eval x).2 with he'|⟨i,hi,hv⟩
    · omega
    · have h₂ := (hl.eval y).1 i hi
      have h₃ := score_mono (x := i) hxy t w
      omega

end DynamicLIS
