module

public import DynamicLIS.Tree

@[expose] public section

/-! A charged static oracle and its maintenance during right-to-left scanning.
    No range-LIS primitive appears in the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

/-- Maximize over first keys above the excluded down-set. -/
def collect (h : Nat) (p : Cut α) : STree α → Paid (List α)
  | .nil => .unit []
  | .tip x t => .unit (if p.test x then [] else t)
  | .fork x l r _ =>
    if p.test x then (collect h p r).map id
    else
      let c := collect h p l
      let d := merge h c.val (agg r)
      ⟨d.val, c.work + d.work + 1⟩

theorem collect_work (h : Nat) (p : Cut α) (s : STree α) :
    (collect h p s).work ≤ (2*h+3) * s.depth + 1 := by
  induction s with
  | nil => simp [collect,Tree.depth,Paid.unit]
  | tip => simp [collect,Tree.depth,Paid.unit]
  | fork x l r c il ir =>
    have h₁ := Nat.mul_le_mul_left (2*h+3) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (2*h+3) (Nat.le_max_right l.depth r.depth)
    have h₃ := merge_work h (collect h p l).val (agg r)
    rw [collect,Tree.depth,Nat.mul_add,Nat.mul_one]
    split <;> simp only [Paid.map] <;> omega

theorem collect_group {h : Nat} {w : List α} {s : STree α} (hs : Static w s)
    (hw : w.length < 2^h) (p : Cut α) :
    Group w (above p s.keys) (collect h p s).val := by
  induction hs with
  | nil => exact Group.emptyKeys _
  | @tip x t g =>
    simp only [Tree.keys,collect,Paid.unit,above_cons]
    split
    · exact Group.emptyKeys _
    · exact g
  | @fork x l r t hp hl hr _ il ir =>
    rw [collect,Tree.keys]
    split
    · rename_i hx
      rw [hp.above_left hx]
      exact ir
    · rename_i hx
      rw [hp.above_right hx]
      exact il.join hr.group (hp.sep.sub List.filter_sublist.subset (List.Subset.refl _)) hw

theorem collect_profile {h : Nat} {w : List α} {s : STree α} (hs : Static w s)
    (hk : w ⊆ s.keys) (hw : w.length < 2^h) (p : Cut α) :
    (collect h p s).val = profile w p := (collect_group hs hw p).asProfile hk

/-- Replace the start profile of the newest letter. -/
def replace (h : Nat) (x : α) (u : List α) : STree α → Paid (STree α)
  | .nil => .unit .nil
  | .tip y _ => .unit (.tip y u)
  | .fork z l r _ =>
    if x < z then
      let a := replace h x u l
      let c := merge h (agg a.val) (agg r)
      ⟨.fork z a.val r c.val, a.work + c.work + 1⟩
    else
      let b := replace h x u r
      let c := merge h (agg l) (agg b.val)
      ⟨.fork z l b.val c.val, b.work + c.work + 1⟩

structure Shape {β γ : Type} (s : Tree α β) (t : Tree α γ) : Prop where
  keys : t.keys = s.keys
  depth : t.depth = s.depth
  nodes : t.nodes = s.nodes

theorem Shape.refl {β : Type} (s : Tree α β) : Shape s s := ⟨rfl,rfl,rfl⟩

theorem Shape.trans {β γ δ : Type} {s : Tree α β} {t : Tree α γ} {u : Tree α δ}
    (ht : Shape s t) (hu : Shape t u) : Shape s u :=
  ⟨hu.keys.trans ht.keys,hu.depth.trans ht.depth,hu.nodes.trans ht.nodes⟩

theorem Shape.fork {β γ : Type} {l r : Tree α β} {l' r' : Tree α γ}
    {x : α} {u : β} {v : γ} (a : Shape l l') (b : Shape r r') :
    Shape (.fork x l r u) (.fork x l' r' v) := by
  constructor
  · simp only [Tree.keys,a.keys,b.keys]
  · simp only [Tree.depth,a.depth,b.depth]
  · simp only [Tree.nodes,a.nodes,b.nodes]

theorem replace_shape (h : Nat) (x : α) (u : List α) (s : STree α) :
    Shape s (replace h x u s).val := by
  induction s with
  | nil => exact Shape.refl _
  | tip => exact ⟨rfl,rfl,rfl⟩
  | fork z l r c il ir =>
    rw [replace]
    split
    · exact il.fork (Shape.refl _)
    · exact (Shape.refl _).fork ir

theorem replace_work (h : Nat) (x : α) (u : List α) (s : STree α) :
    (replace h x u s).work ≤ (2*h+3) * s.depth + 1 := by
  induction s with
  | nil => simp [replace,Tree.depth,Paid.unit]
  | tip => simp [replace,Tree.depth,Paid.unit]
  | fork z l r c il ir =>
    have h₁ := Nat.mul_le_mul_left (2*h+3) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (2*h+3) (Nat.le_max_right l.depth r.depth)
    rw [replace,Tree.depth,Nat.mul_add,Nat.mul_one]
    split
    · have := merge_work h (agg (replace h x u l).val) (agg r)
      dsimp only
      omega
    · have := merge_work h (agg l) (agg (replace h x u r).val)
      dsimp only
      omega

theorem replace_static {h : Nat} {w : List α} {x : α} {s : STree α}
    (hs : Static w s) (hx : x ∈ s.keys) (hn : (x::w).length < 2^h) :
    Static (x::w) (replace h x (start x w) s).val := by
  induction hs with
  | nil => simp [Tree.keys] at hx
  | @tip z t g =>
    have := List.mem_singleton.mp hx
    subst z
    exact .tip (Group.singleton _ _)
  | @fork z l r t p hl hr _ il ir =>
    rw [Tree.keys] at hx
    rw [replace]
    split
    · rename_i hnz
      have hnr := p.left hnz
      have h₁ := il ((List.mem_append.mp hx).resolve_right hnr)
      have h₂ := hr.outside hnr
      have hp : Pivot z (replace h x (start x w) l).val.keys r.keys := by
        rw [(replace_shape _ _ _ _).keys]
        exact p
      exact .fork hp h₁ h₂ (h₁.group.join h₂.group hp.sep hn)
    · rename_i hnz
      have hnl := p.right hnz
      have h₁ := hl.outside hnl
      have h₂ := ir ((List.mem_append.mp hx).resolve_left hnl)
      have hp : Pivot z l.keys (replace h x (start x w) r).val.keys := by
        rw [(replace_shape _ _ _ _).keys]
        exact p
      exact .fork hp h₁ h₂ (h₁.group.join h₂.group hp.sep hn)

/-- Occupied leaves are overwritten once per occurrence, not once per pair
    of letters. A single root can be reused for all row extractions. -/
def scan (h : Nat) (s : STree α) : List α → Paid (STree α)
  | [] => .unit s
  | x::w =>
    let a := scan h s w
    let b := collect h (.le x) a.val
    let c := replace h x (x::b.val) a.val
    ⟨c.val, a.work + b.work + c.work + 1⟩

theorem scan_shape (h : Nat) (s : STree α) (w : List α) : Shape s (scan h s w).val := by
  induction w with
  | nil => exact Shape.refl _
  | cons x w ih => exact ih.trans (replace_shape _ _ _ _)

def scanRate (h : Nat) := 2 * ((2*h+3)*h+1) + 1

theorem scan_work (h : Nat) (s : STree α) (w : List α) (hd : s.depth ≤ h) :
    (scan h s w).work ≤ scanRate h * w.length + 1 := by
  induction w with
  | nil => simp [scan,Paid.unit]
  | cons x w ih =>
    rw [scan,List.length_cons,Nat.mul_succ]
    dsimp only
    have h₁ := collect_work h (.le x) (scan h s w).val
    have h₂ := replace_work h x (x::(collect h (.le x) (scan h s w).val).val) (scan h s w).val
    have h₃ := Nat.mul_le_mul_left (2*h+3) hd
    rw [(scan_shape _ _ _).depth] at h₁ h₂
    unfold scanRate at *
    omega

theorem scan_static {h : Nat} {s : STree α} {w : List α} (hs : Static [] s)
    (hk : w ⊆ s.keys) (hn : w.length < 2^h) : Static w (scan h s w).val := by
  induction w with
  | nil => exact hs
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.cons_subset.mp hk
    have hl : w.length < 2^h := Nat.lt_of_succ_lt hn
    have hc := ih hw hl
    have he := (scan_shape h s w).keys
    have h₁ : w ⊆ (scan h s w).val.keys := he.symm ▸ hw
    have h₂ : x ∈ (scan h s w).val.keys := he.symm ▸ hx
    rw [scan]
    dsimp only
    rw [collect_profile hc h₁ hl]
    exact replace_static hc h₂ hn

end DynamicLIS
