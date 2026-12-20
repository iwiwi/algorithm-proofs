module

public import DynamicLIS.Build

@[expose] public section

/-! Selective repair. The untouched child of a search path has all its row
    offsets shifted by the same amount, including a possible shift of zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def Uniform (t u k : List α) : Prop :=
  ∀ a ∈ k, ∀ b ∈ k, rank t (.lt a) + rank u (.lt b) = rank u (.lt a) + rank t (.lt b)

theorem Uniform.sub {t u k l : List α} (h : Uniform t u k) (hs : l ⊆ k) : Uniform t u l :=
  fun a ha b hb => h a (hs ha) b (hs hb)

theorem Uniform.cmp {t u k : List α} {x z y : α} (h : Uniform t u k)
    (hx : x ∈ k) (hz : z ∈ k) (hxy : x ≤ y) (hzy : z ≤ y)
    (w : List α) (hs : score t w y x ≤ score t w y z) :
    score u w y x ≤ score u w y z := by
  have := h x hx z hz
  simp only [score,ite_eq_left hxy,ite_eq_left hzy] at hs ⊢
  omega

theorem Dominates.shift {t u k l r w : List α} {y : α} (d : Dominates w t l r y)
    (h : Uniform t u k) (hl : l ⊆ k) (hr : r ⊆ k) : Dominates w u l r y := by
  intro x hx hxy
  obtain ⟨z,hz,hzy,hv⟩ := d x hx hxy
  exact ⟨z,hz,hzy,h.cmp (hl hx) (hr hz) hxy hzy _ hv⟩

theorem Switch.shift {t u l r w : List α} {c : Option α} (d : Switch w t l r c)
    (h : Uniform t u (l ++ r)) : Switch w u l r c := by
  intro y
  specialize d y
  split
  · rename_i hy
    rw [ite_eq_left hy] at d
    exact Dominates.shift d h (List.subset_append_left _ _) (List.subset_append_right _ _)
  · rename_i hy
    rw [ite_eq_right hy] at d
    exact Dominates.shift d h (List.subset_append_right _ _) (List.subset_append_left _ _)

theorem Valid.shift {t u w : List α} {s : DTree α} (hs : Valid w t s)
    (h : Uniform t u s.keys) : Valid w u s := by
  induction hs with
  | nil => exact .nil
  | tip hx => exact .tip hx
  | fork p _ _ ok il ir =>
    rw [Tree.keys] at h
    exact .fork p (il (h.sub (List.subset_append_left _ _)))
      (ir (h.sub (List.subset_append_right _ _))) (ok.shift h)

def Delta (t u : List α) (x : α) := Extra t u x ∨ Extra u t x

theorem Delta.below {t u k : List α} {x : α} (d : Delta t u x)
    (hk : ∀ a ∈ k, a ≤ x) : Uniform t u k := by
  intro a ha b hb
  have h₁ := Std.not_lt.mpr (hk a ha)
  have h₂ := Std.not_lt.mpr (hk b hb)
  rcases d with h|h <;> simp only [h.rank,Cut.lt_test,ite_eq_right h₁,ite_eq_right h₂] <;> omega

theorem Delta.above {t u k : List α} {x : α} (d : Delta t u x)
    (hk : ∀ a ∈ k, x < a) : Uniform t u k := by
  intro a ha b hb
  rcases d with h|h <;> simp only [h.rank,Cut.lt_test,ite_eq_left (hk a ha),
    ite_eq_left (hk b hb)] <;> omega

/-- u is the new input. A whole child can be reused with its old switch. -/
def refresh (h : Nat) (k u : List α) (x : α) : DTree α → Paid (DTree α)
  | .nil => .unit .nil
  | .tip z t => .unit (.tip z t)
  | .fork z l r _ =>
    if x < z then
      let a := refresh h k u x l
      let v := link h k u z a.val r
      ⟨v.val, a.work + v.work + 1⟩
    else
      let b := refresh h k u x r
      let v := link h k u z l b.val
      ⟨v.val, b.work + v.work + 1⟩

theorem refresh_shape (h : Nat) (k u : List α) (x : α) (s : DTree α) :
    Shape s (refresh h k u x s).val := by
  induction s with
  | nil | tip => exact Shape.refl _
  | fork _ _ _ _ il ir =>
    rw [refresh]
    split
    · exact il.fork (Shape.refl _)
    · exact (Shape.refl _).fork ir

theorem refresh_valid {h : Nat} {w t u k : List α} {x : α} {s : DTree α}
    (v : Valid w t s) (d : Delta t u x) (hs : Sorted k) (hn : k.length < 2^h)
    (hk : w ⊆ k) : Valid w u (refresh h k u x s).val := by
  induction v with
  | nil => exact .nil
  | tip hx => exact .tip hx
  | @fork z l r c p hl hr _ il ir =>
    rw [refresh]
    split
    · rename_i hx
      have hr' := hr.shift (d.above fun a ha => Std.lt_of_lt_of_le hx (p.2 a ha))
      dsimp only
      refine link_valid il hr' ?_ hs hn hk
      rw [(refresh_shape _ _ _ _ _).keys]
      exact p
    · rename_i hx
      have hl' := hl.shift (d.below fun a ha =>
        Std.le_trans (Std.le_of_lt (p.1 a ha)) (Std.not_lt.mp hx))
      dsimp only
      refine link_valid hl' ir ?_ hs hn hk
      rw [(refresh_shape _ _ _ _ _).keys]
      exact p

def repairRate (h : Nat) := (linkRate h + 1) * h + 1

theorem refresh_work_depth {h : Nat} {s : DTree α} (hs : s.depth ≤ h) (k u : List α) (x : α) :
    (refresh h k u x s).work ≤ (linkRate h + 1) * s.depth + 1 := by
  induction s with
  | nil | tip => simp [refresh,Tree.depth,Paid.unit]
  | fork z l r c il ir =>
    simp only [Tree.depth] at hs
    have hl : l.depth ≤ h := by omega
    have hr : r.depth ≤ h := by omega
    specialize il hl
    specialize ir hr
    rw [refresh,Tree.depth,Nat.mul_add,Nat.mul_one]
    split
    · have h₁ : (refresh h k u x l).val.depth ≤ h := by
        rw [(refresh_shape _ _ _ _ _).depth]
        exact hl
      have h₂ := link_work h₁ hr k u z
      have h₃ := Nat.mul_le_mul_left (linkRate h + 1) (Nat.le_max_left l.depth r.depth)
      dsimp only
      omega
    · have h₁ : (refresh h k u x r).val.depth ≤ h := by
        rw [(refresh_shape _ _ _ _ _).depth]
        exact hr
      have h₂ := link_work hl h₁ k u z
      have h₃ := Nat.mul_le_mul_left (linkRate h + 1) (Nat.le_max_right l.depth r.depth)
      dsimp only
      omega

theorem refresh_work {h : Nat} {s : DTree α} (hs : s.depth ≤ h) (k u : List α) (x : α) :
    (refresh h k u x s).work ≤ repairRate h :=
  Nat.le_trans (refresh_work_depth hs k u x)
    (Nat.succ_le_succ (Nat.mul_le_mul_left (linkRate h + 1) hs))

end DynamicLIS
