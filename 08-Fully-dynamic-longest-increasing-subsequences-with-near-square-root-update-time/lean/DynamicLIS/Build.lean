module

public import DynamicLIS.Envelope

@[expose] public section

/-! Building dynamic switch trees from the static group tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def link (h : Nat) (k t : List α) (z : α) (l r : DTree α) : Paid (DTree α) :=
  (seek (wins t l r) h k).map (.fork z l r ·)

def linkRate (h : Nat) := (2*h+4)*h + 2

theorem link_work {h : Nat} {l r : DTree α} (hl : l.depth ≤ h) (hr : r.depth ≤ h)
    (k t : List α) (z : α) : (link h k t z l r).work ≤ linkRate h := by
  have hw : ∀ x, (wins t l r x).work ≤ 2*h+3 := by
    intro x
    have := evalTree_work t x l
    have := evalTree_work t x r
    simp only [wins]
    omega
  have : (seek (wins t l r) h k).work ≤ (2*h+4)*h + 1 := seek_work hw h k
  unfold linkRate
  simp only [link,Paid.map]
  omega

theorem link_valid {h : Nat} {w t k : List α} {l r : DTree α} {z : α}
    (hl : Valid w t l) (hr : Valid w t r) (p : Pivot z l.keys r.keys)
    (hs : Sorted k) (hn : k.length < 2^h) (hk : w ⊆ k) :
    Valid w t (link h k t z l r).val := by
  have he := seek_exact (wins_rising hl hr p.sep) hs hn (wins_witness hl hr hk)
  refine .fork p hl hr ?_
  intro y
  specialize he y
  rw [wins_iff] at he
  split
  · rename_i hy
    exact dominates_of_le hl.subset (hl.eval y) (hr.eval y) (Nat.le_of_lt (he.mp hy))
  · rename_i hy
    exact dominates_of_le hr.subset (hr.eval y) (hl.eval y) (Nat.le_of_not_lt fun h => hy (he.mpr h))

/-- 'full' is fixed while the last argument visits all subtrees. -/
def compileRows (h : Nat) (k t : List α) (full : STree α) : STree α → Paid (DTree α)
  | .nil => .unit .nil
  | .tip x _ => (collect h (.lt x) full).map (.tip x ·)
  | .fork z l r _ =>
    let a := compileRows h k t full l
    let b := compileRows h k t full r
    let c := link h k t z a.val b.val
    ⟨c.val,a.work + b.work + c.work + 1⟩

theorem compile_shape (h : Nat) (k t : List α) (full s : STree α) :
    Shape s (compileRows h k t full s).val := by
  induction s with
  | nil | tip => exact ⟨rfl,rfl,rfl⟩
  | fork _ _ _ _ il ir => exact il.fork ir

theorem compile_valid {h : Nat} {w k : List α} {full s : STree α}
    (hf : Static w full) (hs : Static w s) (h₁ : w ⊆ full.keys) (h₂ : s.keys ⊆ w)
    (hw : w.length < 2^h) (hk : w ⊆ k) (hks : Sorted k) (hkn : k.length < 2^h)
    (t : List α) : Valid w t (compileRows h k t full s).val := by
  induction hs with
  | nil => exact .nil
  | @tip x g htip =>
    simp only [compileRows,Paid.map,collect_profile hf h₁ hw]
    exact .tip (h₂ (by simp [Tree.keys]))
  | @fork z l r g hp hl hr _ il ir =>
    have hsl : l.keys ⊆ w := (List.subset_append_left _ r.keys).trans h₂
    have hsr : r.keys ⊆ w := (List.subset_append_right l.keys _).trans h₂
    rw [compileRows]
    dsimp only
    refine link_valid (il hsl) (ir hsr) ?_ hks hkn hk
    rw [(compile_shape _ _ _ _ _).keys,(compile_shape _ _ _ _ _).keys]
    exact hp

def buildRate (h : Nat) := linkRate h + 2

theorem compile_work {h : Nat} (k t : List α) {full s : STree α}
    (hf : full.depth ≤ h) (hs : s.depth ≤ h) :
    (compileRows h k t full s).work ≤ buildRate h * s.nodes := by
  induction s with
  | nil => simp [compileRows,Paid.unit,Tree.nodes,buildRate]
  | tip x t' =>
    have h₁ := collect_work h (.lt x) full
    have h₂ := Nat.mul_le_mul_left (2*h+3) hf
    have h₃ := Nat.mul_le_mul_right h (show 2*h+3 ≤ 2*h+4 from Nat.le_succ _)
    simp only [compileRows,Paid.map,Tree.nodes,Nat.mul_one,buildRate,linkRate]
    omega
  | fork z l r g il ir =>
    simp only [Tree.depth] at hs
    have hl : l.depth ≤ h := by omega
    have hr : r.depth ≤ h := by omega
    specialize il hl
    specialize ir hr
    have dl : (compileRows h k t full l).val.depth ≤ h :=
      by rw [(compile_shape h k t full l).depth]; exact hl
    have dr : (compileRows h k t full r).val.depth ≤ h :=
      by rw [(compile_shape h k t full r).depth]; exact hr
    have := link_work dl dr k t z
    rw [compileRows]
    simp only [Tree.nodes,Nat.mul_add,Nat.mul_one]
    unfold buildRate at *
    omega

end DynamicLIS
