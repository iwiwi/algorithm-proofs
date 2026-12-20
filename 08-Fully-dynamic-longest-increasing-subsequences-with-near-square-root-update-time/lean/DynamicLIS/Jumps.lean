module

public import DynamicLIS.Compact

@[expose] public section

/-!
An aligned tree of nonnegative increments. Unlike unit profiles, a
dynamic row group can have a jump larger than one. The shape argument
plays the role of the common coordinate subdivision in the implementation.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

inductive Counts where
  | leaf (n : Nat)
  | node (total : Nat) (left right : Counts)
  deriving Repr

def mass : Counts → Nat
  | .leaf n | .node n _ _ => n

def pair (a b : Counts) : Counts := .node (mass a + mass b) a b

@[simp] theorem mass_leaf (n : Nat) : mass (.leaf n) = n := rfl
@[simp] theorem mass_pair (a b : Counts) : mass (pair a b) = mass a + mass b := rfl

inductive Aligned : Tree α β → Counts → Prop where
  | nil : Aligned .nil (.leaf 0)
  | tip {x v n} : Aligned (.tip x v) (.leaf n)
  | fork {z l r v a b} (hp : Pivot z l.keys r.keys)
      (hl : Aligned l a) (hr : Aligned r b) :
      Aligned (.fork z l r v) (pair a b)

def get (y : α) : Tree α β → Counts → Paid Nat
  | .nil,_ => .unit 0
  | .tip x _,.leaf n => .unit (if x ≤ y then n else 0)
  | .fork z l r _, .node _ a b =>
    if y < z then (get y l a).map id else (get y r b).map (mass a + ·)
  | _,_ => .unit 0

def atKey (s : Tree α β) (a : Counts) (y : α) := (get y s a).val

theorem get_work (y : α) {s : Tree α β} {a : Counts} (ha : Aligned s a) :
    (get y s a).work ≤ s.depth + 1 := by
  induction ha with
  | nil | tip => exact Nat.le_refl _
  | fork _ _ _ hl hr =>
    rw [pair,get,Tree.depth]
    split <;> simp only [Paid.map] <;> omega

@[simp] theorem at_nil (y : α) : atKey (.nil : Tree α β) (.leaf 0) y = 0 := rfl

@[simp] theorem at_tip (x y : α) (v : List α) (n : Nat) :
    atKey (.tip x v : Tree α β) (.leaf n) y = if x ≤ y then n else 0 := rfl

theorem at_fork (l r : Tree α β) (a b : Counts) (x y : α) (v : β) :
    atKey (.fork x l r v) (pair a b) y =
      if y < x then atKey l a y else mass a + atKey r b y := by
  simp only [atKey,pair,get]
  split <;> rfl

theorem Aligned.le {s : Tree α β} {a : Counts} (h : Aligned s a) (y : α) :
    atKey s a y ≤ mass a := by
  induction h with
  | nil => exact Nat.le_refl _
  | tip => simp only [at_tip,mass_leaf]; split <;> omega
  | fork _ _ _ hl hr =>
    rw [at_fork,mass_pair]
    split <;> omega

theorem Aligned.zero {s : Tree α β} {a : Counts} (h : Aligned s a)
    (he : s.keys = []) : mass a = 0 := by
  induction h with
  | nil => rfl
  | tip => simp [Tree.keys] at he
  | fork _ _ _ ih₁ ih₂ =>
    simp only [Tree.keys,List.append_eq_nil_iff] at he
    rw [mass_pair,ih₁ he.1,ih₂ he.2]

theorem Aligned.full {s : Tree α β} {a : Counts} (h : Aligned s a) {y : α}
    (hy : ∀ x ∈ s.keys, x ≤ y) : atKey s a y = mass a := by
  induction h with
  | nil => rfl
  | @tip x _ _ =>
    rw [at_tip,ite_eq_left (hy x (by simp [Tree.keys]))]
    rfl
  | @fork z l r v a b hp _ _ hl hr =>
    rw [Tree.keys] at hy
    rw [at_fork,mass_pair]
    specialize hl fun x hx => hy x (List.mem_append_left _ hx)
    specialize hr fun x hx => hy x (List.mem_append_right _ hx)
    split
    · rename_i hn
      have he : r.keys = [] := by
        cases hk : r.keys with
        | nil => rfl
        | cons x xs =>
          have hzx := hp.2 x (by simp [hk])
          have hxy := hy x (List.mem_append_right _ (by simp [hk]))
          exact False.elim (Std.not_lt.mpr (Std.le_trans hzx hxy) hn)
      have hb : mass b = 0 := Aligned.zero (by assumption) he
      omega
    · rw [hr]

theorem Aligned.empty {s : Tree α β} {a : Counts} (h : Aligned s a) {y : α}
    (hy : ∀ x ∈ s.keys, y < x) : atKey s a y = 0 := by
  induction h with
  | nil => rfl
  | @tip x _ _ =>
    have hn := ((Std.LawfulOrderLT.lt_iff _ _).mp (hy x (by simp [Tree.keys]))).2
    rw [at_tip,ite_eq_right hn]
  | @fork z l r v a b hp ha _ hl hr =>
    rw [Tree.keys] at hy
    rw [at_fork]
    specialize hl fun x hx => hy x (List.mem_append_left _ hx)
    specialize hr fun x hx => hy x (List.mem_append_right _ hx)
    split
    · exact hl
    · rename_i hn
      have hh := ha.full (y := y) fun i hi =>
        Std.le_trans (Std.le_of_lt (hp.1 i hi)) (Std.not_lt.mp hn)
      omega

/-- If there is a positive count there is a key of the subdivision
    attaining all its mass. -/
theorem Aligned.last {s : Tree α β} {a : Counts} (h : Aligned s a) (hp : 0 < mass a) :
    ∃ z ∈ s.keys, ∀ x ∈ s.keys, x ≤ z := by
  have ht : ∃ x ∈ s.keys, (Cut.all : Cut α).test x = true := by
    induction h with
    | nil => simp at hp
    | @tip x _ _ => exact ⟨x,by simp [Tree.keys],rfl⟩
    | @fork z l r v a b _ _ _ il ir =>
      rw [mass_pair] at hp
      rw [Tree.keys]
      by_cases hh : 0 < mass a
      · obtain ⟨x,hx,hp⟩ := il hh
        exact ⟨x,List.mem_append_left _ hx,hp⟩
      · obtain ⟨x,hx,hp⟩ := ir (by omega)
        exact ⟨x,List.mem_append_right _ hx,hp⟩
  obtain ⟨z,hz,_,hu⟩ := cut_floor ht
  exact ⟨z,hz,fun _ hx => hu _ hx rfl⟩

def Cross (s : Tree α β) (a b : Counts) (g : Nat) : Prop :=
  ∀ {x y : α}, x ≤ y → g + atKey s a x < atKey s b x →
    g + atKey s a y < atKey s b y

theorem end_wins {s : Tree α β} {a b : Counts} {g : Nat}
    (ha : Aligned s a) (hb : Aligned s b) (h : Cross s a b g) {x : α}
    (hx : g + atKey s a x < atKey s b x) : g + mass a < mass b := by
  have := hb.le x
  obtain ⟨z,_,hz⟩ := hb.last (by omega)
  rcases casesLE x z with hxz|hzx
  · have he := h hxz hx
    rwa [ha.full hz,hb.full hz] at he
  · have ht : ∀ i ∈ s.keys, i ≤ x := fun i hi => Std.le_trans (hz _ hi) (Std.le_of_lt hzx)
    rwa [ha.full ht,hb.full ht] at hx

end Jumps
end DynamicLIS
