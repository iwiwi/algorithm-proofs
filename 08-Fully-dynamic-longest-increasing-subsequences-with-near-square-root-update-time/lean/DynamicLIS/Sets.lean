module

public import DynamicLIS.Repair

@[expose] public section

/-! Specification of persistent ordered-set insertion and toggling.
    On sorted input each cut is an ordered split, not a linear filter in
    the charged machine. Building the alphabet is charged per insertion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def put (t : List α) (x : α) :=
  t.filter (Cut.lt x).test ++ x :: above (.le x) t

def removeKey (t : List α) (x : α) :=
  t.filter (Cut.lt x).test ++ above (.le x) t

def toggle (t : List α) (c : Option α) :=
  match c with
  | none => t
  | some x =>
    if rank t (.lt x) < rank t (.le x) then removeKey t x else put t x

theorem put_sorted {t : List α} (ht : Sorted t) (x : α) : Sorted (put t x) := by
  have hgt : ∀ z ∈ above (.le x) t, x < z := by
    intro z hz
    exact (casesLE z x).resolve_left fun h => (mem_above.mp hz).2 ((Cut.le_test _ _).mpr h)
  refine List.pairwise_append.mpr ⟨ht.filter _,List.pairwise_cons.mpr ⟨hgt,ht.filter _⟩,?_⟩
  intro z hz y hy
  have hzx := (Cut.lt_test _ _).mp (List.mem_filter.mp hz).2
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hzx
  · exact lt_trans hzx (hgt y hy)

@[simp] theorem mem_put {x z : α} {t : List α} :
    z ∈ put t x ↔ z = x ∨ z ∈ t := by
  simp only [put,List.mem_append,List.mem_cons,List.mem_filter,Cut.lt_test,mem_above,Cut.le_test]
  constructor
  · rintro (⟨h,_⟩|h|⟨h,_⟩)
    · exact .inr h
    · exact .inl h
    · exact .inr h
  · rintro (rfl|h)
    · exact .inr (.inl rfl)
    · rcases casesCmp z x with he|he|he
      · exact .inl ⟨h,he⟩
      · exact .inr (.inl he)
      · exact .inr (.inr ⟨h,(Std.LawfulOrderLT.lt_iff _ _).mp he |>.2⟩)

theorem put_bound (t : List α) (x : α) : (put t x).length ≤ t.length + 1 := by
  have h₁ := rank_lt_le x t
  have h₂ := rank_gap (p := Cut.le x) (q := .all) (fun _ _ => rfl) t
  simp only [rank_all] at h₂
  simp only [put,List.length_append,List.length_cons]
  change rank t (.lt x) + _ ≤ _
  omega

theorem Extra.split {a b : List α} {x : α} (ht : Sorted (a ++ x::b)) :
    let s := a ++ b
    let t := a ++ x::b
    s.filter (Cut.lt x).test = a ∧ above (.le x) s = b ∧
    t.filter (Cut.lt x).test = a ∧ above (.le x) t = b ∧
    DynamicLIS.rank s (.lt x) = DynamicLIS.rank s (.le x) := by
  obtain ⟨_,hc,hl⟩ := List.pairwise_append.mp ht
  have h₁ : ∀ z ∈ a, z < x := fun z hz => hl _ hz x (by simp)
  have h₂ := (List.pairwise_cons.mp hc).1
  have ha : a.filter (Cut.lt x).test = a :=
    List.filter_eq_self.mpr fun z hz => (Cut.lt_test _ _).mpr (h₁ z hz)
  have ha' : above (.le x) a = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp [Std.le_of_lt (h₁ _ hz)]
  have hb : b.filter (Cut.lt x).test = [] :=
    List.filter_eq_nil_iff.mpr fun z hz hp =>
      irref x (lt_trans (h₂ z hz) ((Cut.lt_test _ _).mp hp))
  have hb' : above (.le x) b = b := by
    apply List.filter_eq_self.mpr
    intro z hz
    have hn := ((Std.LawfulOrderLT.lt_iff _ _).mp (h₂ z hz)).2
    simp [Bool.eq_false_iff,hn]
  have hle : a.filter (Cut.le x).test = a :=
    List.filter_eq_self.mpr fun z hz => (Cut.le_test _ _).mpr (Std.le_of_lt (h₁ z hz))
  have hr : b.filter (Cut.le x).test = [] :=
    List.filter_eq_nil_iff.mpr fun z hz hp =>
      Std.not_lt.mpr ((Cut.le_test _ _).mp hp) (h₂ z hz)
  have hn : ¬(Cut.lt x).test x = true := fun h => irref _ ((Cut.lt_test _ _).mp h)
  simp only [List.filter_append,ha,hb,List.append_nil,above_append,ha',hb',List.nil_append,
    List.filter_cons_of_neg hn,above_cons,Cut.le_test,ite_eq_left (Std.le_refl x),
    DynamicLIS.rank,hle,hr,and_self]

theorem Extra.put {s t : List α} {x : α} (h : Extra s t x) (ht : Sorted t) :
    toggle s (some x) = t := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨hl,hr,_,_,he⟩ := Extra.split ht
  rw [toggle,ite_eq_right (by omega),DynamicLIS.put,hl,hr]

theorem Extra.remove {s t : List α} {x : α} (h : Extra s t x) (ht : Sorted t) :
    toggle t (some x) = s := by
  have h₀ := rank_strict h.mem
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨_,_,hl,hr,_⟩ := Extra.split ht
  rw [toggle,ite_eq_left h₀,removeKey,hl,hr]

def alphabet : List α → Paid (List α)
  | [] => .unit []
  | x::w => (alphabet w).map (put · x)

theorem alphabet_work (w : List α) : (alphabet w).work = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [alphabet,Paid.map,ih]

theorem alphabet_sorted (w : List α) : Sorted (alphabet w).val := by
  induction w with
  | nil => exact .nil
  | cons x w ih => exact put_sorted ih x

@[simp] theorem alphabet_mem {w : List α} {z : α} : z ∈ (alphabet w).val ↔ z ∈ w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [alphabet,Paid.map,mem_put,ih,List.mem_cons]

theorem alphabet_bound (w : List α) : (alphabet w).val.length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x w ih => exact Nat.le_trans (put_bound _ _) (Nat.succ_le_succ ih)

end DynamicLIS
