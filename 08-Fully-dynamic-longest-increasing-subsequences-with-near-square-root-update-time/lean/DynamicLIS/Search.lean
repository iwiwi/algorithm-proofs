module

public import DynamicLIS.Transfer

@[expose] public section

/-!
Cost model. A frame has bounded local work on words, pointers and ordered
sequence primitives. Calls carry their own frame counts, including every
predicate evaluation in binary search. The ordered sequence instructions are
implemented by persistent balanced search trees in the RAM analysis.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS

structure Paid (β : Type) where
  val : β
  work : Nat
  deriving Repr

def Paid.unit {β : Type} (x : β) : Paid β := ⟨x, 1⟩
def Paid.map {β γ : Type} (a : Paid β) (f : β → γ) : Paid γ := ⟨f a.val, a.work + 1⟩

variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def triggered (c : Option α) (y : α) : Bool :=
  match c with
  | none => false
  | some z => decide (z ≤ y)

theorem triggered_iff {c : Option α} {y : α} :
    triggered c y = true ↔ ∃ z, c = some z ∧ z ≤ y := by
  cases c <;> simp [triggered]

def chooseMin (c d : Option α) : Option α :=
  match c, d with
  | none, q => q
  | q, none => q
  | some x, some y => if x ≤ y then some x else some y

theorem triggered_min {c d : Option α} {y : α} :
    triggered (chooseMin c d) y = true ↔ triggered c y ∨ triggered d y := by
  cases c <;> cases d <;> simp [chooseMin,triggered]
  rename_i x z
  by_cases hx : x ≤ z
  · simp only [ite_eq_left hx,decide_eq_true_eq]
    exact ⟨Or.inl,fun h => h.elim id (Std.le_trans hx)⟩
  · have hzx := (Std.le_total (a := x) (b := z)).resolve_left hx
    simp only [ite_eq_right hx,decide_eq_true_eq]
    exact ⟨Or.inr,fun h => h.elim (Std.le_trans hzx) id⟩

/-- A monotone test over arbitrary comparable keys. -/
def Rising (f : α → Paid Bool) : Prop :=
  ∀ {x y}, x ≤ y → (f x).val = true → (f y).val = true

/-- Search a sorted list in at most h probes, for length strictly below 2^h. -/
def seek (f : α → Paid Bool) : Nat → List α → Paid (Option α)
  | 0,_ => .unit none
  | h+1,k =>
    let mid := k.length / 2
    match k[mid]? with
    | none => .unit none
    | some z =>
      let test := f z
      if test.val then
        let a := seek f h (k.take mid)
        ⟨a.val.or (some z), a.work + test.work + 1⟩
      else
        let b := seek f h (k.drop (mid+1))
        ⟨b.val, b.work + test.work + 1⟩

theorem seek_work {f : α → Paid Bool} {p : Nat}
    (hf : ∀ x, (f x).work ≤ p) (h : Nat) (k : List α) :
    (seek f h k).work ≤ (p+1) * h + 1 := by
  induction h generalizing k with
  | zero => simp [seek,Paid.unit]
  | succ h ih =>
    rw [seek,Nat.mul_succ]
    dsimp only
    split
    · simp only [Paid.unit]
      omega
    · rename_i z he
      have := hf z
      split
      · have := ih (k.take (k.length / 2))
        dsimp only
        omega
      · have := ih (k.drop (k.length / 2+1))
        dsimp only
        omega

/-- A first true key among those actually in k. -/
structure Found (f : α → Paid Bool) (k : List α) (c : Option α) : Prop where
  valid : ∀ z, c = some z → z ∈ k ∧ (f z).val = true
  least : ∀ z ∈ k, (f z).val = true → triggered c z = true

theorem Found.nil {f : α → Paid Bool} : Found f [] none := by
  constructor <;> simp

theorem Found.left {f : α → Paid Bool} {l r : List α} {x : α} {c : Option α}
    (h : Found f l c) (hx : (f x).val) (hs : Sorted (l ++ x::r)) :
    Found f (l ++ x::r) (c.or (some x)) := by
  obtain ⟨_,hr,hlr⟩ := List.pairwise_append.mp hs
  have hx' : ∀ y ∈ x::r, x ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Std.le_refl _
    · exact Std.le_of_lt ((List.pairwise_cons.mp hr).1 _ hy)
  constructor
  · intro z hz
    cases c with
    | none =>
      have he : x = z := Option.some.inj hz
      subst z
      exact ⟨by simp,hx⟩
    | some a =>
      obtain ⟨hm,hp⟩ := h.valid z hz
      exact ⟨List.mem_append_left _ hm,hp⟩
  · intro z hz hp
    rcases List.mem_append.mp hz with hm|hm
    · obtain ⟨a,rfl,ha⟩ := triggered_iff.mp (h.least z hm hp)
      exact triggered_iff.mpr ⟨a,rfl,ha⟩
    · cases c with
      | none => exact triggered_iff.mpr ⟨x,rfl,hx' z hm⟩
      | some a =>
        exact triggered_iff.mpr ⟨a,rfl, Std.le_of_lt (hlr a (h.valid a rfl).1 _ hm)⟩

theorem Found.right {f : α → Paid Bool} {l r : List α} {x : α} {c : Option α}
    (h : Found f r c) (hf : Rising f) (hx : ¬(f x).val = true)
    (hs : Sorted (l ++ x::r)) : Found f (l ++ x::r) c := by
  obtain ⟨_,_,hlr⟩ := List.pairwise_append.mp hs
  constructor
  · intro z hz
    obtain ⟨hm,hp⟩ := h.valid z hz
    exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hm),hp⟩
  · intro z hz hp
    rcases List.mem_append.mp hz with hm|hm
    · exact False.elim (hx (hf (Std.le_of_lt (hlr z hm x (by simp))) hp))
    · rcases List.mem_cons.mp hm with rfl|hm
      · exact False.elim (hx hp)
      · exact h.least _ hm hp

theorem seek_found {f : α → Paid Bool} (hf : Rising f) {h : Nat} {k : List α}
    (hs : Sorted k) (hl : k.length < 2 ^ h) :
    Found f k (seek f h k).val := by
  induction h generalizing k with
  | zero =>
    have he : k = [] := by simpa using hl
    subst k
    exact .nil
  | succ h ih =>
    rw [seek]
    dsimp only
    split
    · rename_i hn
      have := List.getElem?_eq_none_iff.mp hn
      have he : k = [] := List.length_eq_zero_iff.mp (by omega)
      subst k
      exact .nil
    · rename_i z hz
      obtain ⟨hm,hz'⟩ := List.getElem?_eq_some_iff.mp hz
      let mid := k.length / 2
      have he : k.take mid ++ z::k.drop (mid+1) = k := by
        rw [← hz',← List.drop_eq_getElem_cons hm,List.take_append_drop]
      have hsort : Sorted (k.take mid ++ z::k.drop (mid+1)) := he.symm ▸ hs
      rw [Nat.pow_succ] at hl
      split
      · rename_i hx
        have hc := ih (k := k.take mid) hs.take (by simp only [List.length_take,mid]; omega)
        have h' := hc.left hx hsort
        rw [he] at h'
        exact h'
      · rename_i hx
        have hc := ih (k := k.drop (mid+1)) hs.drop (by simp only [List.length_drop,mid]; omega)
        have h' := hc.right hf hx hsort
        rw [he] at h'
        exact h'

theorem Found.triggers {f : α → Paid Bool} {k : List α} {c : Option α}
    (h : Found f k c) (hf : Rising f) {y : α} (ht : triggered c y = true) :
    (f y).val = true := by
  obtain ⟨x,he,hxy⟩ := triggered_iff.mp ht
  exact hf hxy (h.valid _ he).2

/-- Search on an alphabet suffices if each true query has a true witness
    in the alphabet no larger than it. -/
theorem seek_exact {f : α → Paid Bool} (hf : Rising f) {h : Nat} {k : List α}
    (hs : Sorted k) (hl : k.length < 2 ^ h)
    (hw : ∀ y, (f y).val = true → ∃ x ∈ k, x ≤ y ∧ (f x).val = true) (y : α) :
    triggered (seek f h k).val y = true ↔ (f y).val = true := by
  have a := seek_found hf hs hl
  refine ⟨a.triggers hf, fun hy => ?_⟩
  obtain ⟨x,hx,hxy,hp⟩ := hw y hy
  obtain ⟨z,he,hz⟩ := triggered_iff.mp (a.least x hx hp)
  exact triggered_iff.mpr ⟨z,he,Std.le_trans hz hxy⟩

end DynamicLIS
