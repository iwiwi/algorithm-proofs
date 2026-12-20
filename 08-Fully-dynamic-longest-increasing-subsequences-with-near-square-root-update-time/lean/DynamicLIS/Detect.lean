module

public import DynamicLIS.Sets

@[expose] public section

/-! Locating a single changed top from a rank oracle. Three searches
    cover the old set, the new input, and the local block alphabet.
    No search over the underlying (possibly infinite) key universe. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def Close (s t : List α) := Near s t ∨ Near t s

theorem Close.run {s t : List α} (h : Close s t) (hs : Sorted s) (ht : Sorted t)
    (w : List α) : Close (DynamicLIS.run s w) (DynamicLIS.run t w) :=
  h.imp (fun a => a.run ht w) (fun b => b.run hs w)

theorem Close.cases {s t : List α} (h : Close s t) : s = t ∨ ∃ x, Delta s t x := by
  rcases h with h|h
  · rcases h.cases with rfl|⟨x,hx⟩
    · exact .inl rfl
    · exact .inr ⟨x,.inl hx⟩
  · rcases h.cases with rfl|⟨x,hx⟩
    · exact .inl rfl
    · exact .inr ⟨x,.inr hx⟩

theorem Delta.different {s t : List α} {x : α} (h : Delta s t x) (y : α) :
    rank s (.le y) ≠ rank t (.le y) ↔ x ≤ y := by
  rcases h with h|h
  · exact h.changed
  · exact ne_comm.trans h.changed

theorem Delta.apply {s t : List α} {x : α} (h : Delta s t x) (hs : Sorted s) (ht : Sorted t) :
    toggle s (some x) = t := h.elim (fun e => e.put ht) (fun e => e.remove hs)

def changed (s : List α) (f : α → Paid Nat) (y : α) :=
  (f y).map (fun z => decide (rank s (.le y) ≠ z))

def detect (h : Nat) (s a b : List α) (f : α → Paid Nat) : Paid (Option α) :=
  let u := seek (changed s f) h s
  let v := seek (changed s f) h a
  let w := seek (changed s f) h b
  ⟨chooseMin u.val (chooseMin v.val w.val), u.work + v.work + w.work + 1⟩

theorem detect_work {p : Nat} {f : α → Paid Nat} (hf : ∀ y, (f y).work ≤ p)
    (h : Nat) (s a b : List α) :
    (detect h s a b f).work ≤ 3*((p+2)*h+1)+1 := by
  have hc : ∀ y, (changed s f y).work ≤ p+1 := fun y => Nat.succ_le_succ (hf y)
  have h₁ : (seek (changed s f) h s).work ≤ (p+2)*h+1 := seek_work hc h _
  have h₂ : (seek (changed s f) h a).work ≤ (p+2)*h+1 := seek_work hc h _
  have h₃ : (seek (changed s f) h b).work ≤ (p+2)*h+1 := seek_work hc h _
  simp only [detect]
  omega

def Located (s t : List α) (c : Option α) : Prop :=
  match c with
  | none => s = t
  | some x => Delta s t x

theorem Located.apply {s t : List α} {c : Option α} (h : Located s t c) (hs : Sorted s)
    (ht : Sorted t) : toggle s c = t := by
  cases c with
  | none => exact h
  | some x => exact Delta.apply h hs ht

structure Fits (h : Nat) (t : List α) : Prop where
  sorted : Sorted t
  size : t.length < 2^h

theorem Fits.empty (h : Nat) : Fits h ([] : List α) :=
  ⟨.nil,Nat.pow_pos (by decide)⟩

theorem detect_iff {h : Nat} {s a b : List α} {f : α → Paid Nat}
    (hs : Fits h s) (ha : Fits h a) (hb : Fits h b) (hm : Rising (changed s f))
    (hw : ∀ y, (changed s f y).val = true →
      ∃ x, (x ∈ s ∨ x ∈ a ∨ x ∈ b) ∧ x ≤ y ∧ (changed s f x).val = true)
    (y : α) : triggered (detect h s a b f).val y = true ↔ (changed s f y).val = true := by
  have ht := seek_found hm hs.sorted hs.size
  have hu := seek_found hm ha.sorted ha.size
  have hv := seek_found hm hb.sorted hb.size
  simp only [detect,triggered_min]
  constructor
  · rintro (h'|h'|h')
    · exact ht.triggers hm h'
    · exact hu.triggers hm h'
    · exact hv.triggers hm h'
  · intro hy
    obtain ⟨x,hx,hxy,hp⟩ := hw y hy
    have go {c : Option α} (h : triggered c x = true) : triggered c y = true := by
      obtain ⟨z,he,hz⟩ := triggered_iff.mp h
      exact triggered_iff.mpr ⟨z,he,Std.le_trans hz hxy⟩
    rcases hx with hx|hx|hx
    · exact .inl (go (ht.least x hx hp))
    · exact .inr (.inl (go (hu.least x hx hp)))
    · exact .inr (.inr (go (hv.least x hx hp)))

theorem detect_ok {h : Nat} {s t a b : List α} {f : α → Paid Nat}
    (hs : Fits h s) (ha : Fits h a) (hb : Fits h b) (hc : Close s t)
    (hk : t ⊆ a ++ b) (hf : ∀ y, (f y).val = rank t (.le y)) :
    Located s t (detect h s a b f).val := by
  have he : ∀ y, (changed s f y).val = true ↔ rank s (.le y) ≠ rank t (.le y) := by
    intro y
    simp only [changed,Paid.map,hf,decide_eq_true_eq]
  rcases hc.cases with rfl|⟨x,hx⟩
  · have hn (y : α) : ¬(changed s f y).val = true := fun h => (he y).mp h rfl
    have hm : Rising (changed s f) := fun {x _} _ hx => False.elim (hn x hx)
    have ht := detect_iff hs ha hb hm (fun y hy => False.elim (hn y hy))
    cases hd : (detect h s a b f).val with
    | none => exact rfl
    | some z =>
      have h' := ht z
      rw [hd] at h'
      exact False.elim (hn z (h'.mp (triggered_iff.mpr ⟨z,rfl,Std.le_refl z⟩)))
  · have hr (y : α) : (changed s f y).val = true ↔ x ≤ y := (he y).trans (hx.different y)
    have hm : Rising (changed s f) := fun {i j} hij hi =>
      (hr j).mpr (Std.le_trans ((hr i).mp hi) hij)
    have hmem : x ∈ s ∨ x ∈ a ∨ x ∈ b := by
      rcases hx with hx|hx
      · exact .inr (List.mem_append.mp (hk hx.mem))
      · exact .inl hx.mem
    have ht := detect_iff hs ha hb hm (fun y hy =>
      ⟨x,hmem,(hr y).mp hy,(hr x).mpr (Std.le_refl _)⟩)
    have h₁ := (ht x).mpr ((hr x).mpr (Std.le_refl _))
    obtain ⟨z,hz,hzx⟩ := triggered_iff.mp h₁
    have h₂ := ht z
    rw [hz] at h₂ ⊢
    have hxz := (hr z).mp (h₂.mp (triggered_iff.mpr ⟨z,rfl,Std.le_refl _⟩))
    rw [Std.le_antisymm hzx hxz]
    exact hx

def locate (h : Nat) (s t : List α) := detect h s t [] fun y => .unit (rank t (.le y))

theorem locate_ok {h : Nat} {s t : List α} (hs : Fits h s) (ht : Fits h t)
    (hc : Close s t) : Located s t (locate h s t).val :=
  detect_ok hs ht (Fits.empty _) hc (List.subset_append_left _ _) (fun _ => rfl)

theorem locate_work (h : Nat) (s t : List α) :
    (locate h s t).work ≤ 3*(3*h+1)+1 :=
  detect_work (p := 1) (f := fun y => .unit (rank t (.le y))) (fun _ => Nat.le_refl 1) h s t []

end DynamicLIS
