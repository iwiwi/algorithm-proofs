module

public import DynamicLIS.Rebase

@[expose] public section

/-! Initialization and query of the dynamic tree of normalized curves.
The static scan result is a scratch object and can be released after
assembly except for subtrees shared by surviving profiles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

inductive Ready (s : Tree α β) (w t : List α) : Bundle α → Prop where
  | nil {c} (h : Normal s w t [] c) : Ready s w t (.nil c)
  | tip {x c} (h : Normal s w t [x] c) : Ready s w t (.tip x c)
  | fork {z l r c} (p : Pivot z l.keys r.keys) (hl : Ready s w t l) (hr : Ready s w t r)
      (h : Normal s w t (l.keys ++ r.keys) c) : Ready s w t (.fork z l r c)

theorem Ready.normal {s : Tree α β} {w t : List α} {v : Bundle α} (h : Ready s w t v) :
    Normal s w t v.keys v.root := by cases h <;> assumption

theorem Ready.shift {s : Tree α β} {w t u : List α} {v : Bundle α} (h : Ready s w t v)
    (d : Uniform t u v.keys) : Ready s w u v := by
  induction h with
  | nil h => exact .nil (h.shift d)
  | tip h => exact .tip (h.shift d)
  | fork p _ _ h il ir =>
    rw [Bundle.keys] at d
    exact .fork p (il (d.sub (List.subset_append_left _ _)))
      (ir (d.sub (List.subset_append_right _ _))) (h.shift d)

def rankAt (H : Nat) (s : Tree α β) (t : List α) (v : Bundle α) (y : α) : Paid Nat :=
  let a := get y s v.root
  ⟨max (rank t (.le y)) (offset t y v.low + a.val),2*H+a.work+1⟩

theorem Ready.rank {s : Tree α β} {w t : List α} {v : Bundle α} (h : Ready s w t v)
    (ht : Sorted t) (hk : w ⊆ v.keys) (H : Nat) (y : α) :
    (rankAt H s t v y).val = DynamicLIS.rank (run t w) (.le y) := by
  simp only [rankAt,Bundle.low_eq]
  exact transfer ht hk (h.normal.atMax y)

theorem Ready.cost {s : Tree α β} {w t : List α} {v : Bundle α} (h : Ready s w t v)
    (H : Nat) (y : α) : (rankAt H s t v y).work ≤ 2*H+s.depth+2 := by
  have := get_work y h.normal.align
  simp only [rankAt]
  omega

def glue (H : Nat) (s : Tree α β) (t : List α) (z : α) (l r : Bundle α) : Paid (Bundle α) :=
  (rebase H s t l.root r.root l.low r.low).map (.fork z l r ·)

theorem glue_ok {s : Tree α β} {w t : List α} {l r : Bundle α} {z : α}
    (hl : Ready s w t l) (hr : Ready s w t r) (p : Pivot z l.keys r.keys)
    (hk : w ⊆ s.keys) (H : Nat) :
    Ready s w t (glue H s t z l r).val ∧ (glue H s t z l r).work ≤ rebaseRate H s.depth + 1 := by
  obtain ⟨hg,hw⟩ := rebase_ok H hl.normal hr.normal p.sep hk
  simp only [glue,Paid.map,Bundle.low_eq]
  exact ⟨.fork p hl hr hg,Nat.succ_le_succ hw⟩

def assemble (H : Nat) (s : Tree α β) (o : Counts) (t : List α) (v : Bundle α) :
    STree α → Paid (Bundle α)
  | .nil => .unit (.nil o)
  | .tip x _ => (gather o (.lt x) v).map (.tip x ·)
  | .fork z l r _ =>
    let a := assemble H s o t v l
    let b := assemble H s o t v r
    let c := glue H s t z a.val b.val
    ⟨c.val,a.work+b.work+c.work+1⟩

theorem assemble_keys (H : Nat) (s : Tree α β) (o : Counts) (t : List α) (v : Bundle α)
    (a : STree α) : (assemble H s o t v a).val.keys = a.keys := by
  induction a with
  | nil | tip => rfl
  | fork z l r c il ir =>
    simp only [assemble,glue,Paid.map,Bundle.keys,Tree.keys,il,ir]

theorem assemble_depth (H : Nat) (s : Tree α β) (o : Counts) (t : List α) (v : Bundle α)
    (a : STree α) : (assemble H s o t v a).val.depth = a.depth := by
  induction a with
  | nil | tip => rfl
  | fork z l r c il ir =>
    simp only [assemble,glue,Paid.map,Bundle.depth,Tree.depth,il,ir]

def perNode (H d : Nat) := (d+2)*d + rebaseRate H d + 2

theorem assemble_ok {s a : STree α} {o : Counts} {w : List α} {v : Bundle α}
    (hz : Encodes s o []) (hs : Static [] a) (hv : Sound s w v) (hd : v.depth = s.depth)
    (hw : w ⊆ v.keys) (hk : w ⊆ s.keys) (ha : a.keys ⊆ w) (H : Nat) (t : List α) :
    Ready s w t (assemble H s o t v a).val ∧
    (assemble H s o t v a).work ≤ perNode H s.depth*a.nodes := by
  induction hs with
  | nil =>
    exact ⟨.nil (Normal.empty hz _ _),by simp [assemble,Paid.unit,Tree.nodes,perNode]⟩
  | @tip x _ _ =>
    obtain ⟨hg,wg⟩ := gather_ok hz hv (.lt x)
    rw [hd] at wg
    refine ⟨.tip (Normal.singleton (hg.profile hw) (ha (by simp [Tree.keys])) _),?_⟩
    simp only [assemble,Paid.map,Tree.nodes,Nat.mul_one,perNode]
    omega
  | @fork z l r _ p hl hr _ il ir =>
    rw [Tree.keys,List.append_subset] at ha
    obtain ⟨hl',wl⟩ := il ha.1
    obtain ⟨hr',wr⟩ := ir ha.2
    have hp : Pivot z (assemble H s o t v l).val.keys (assemble H s o t v r).val.keys := by
      rwa [assemble_keys,assemble_keys]
    obtain ⟨hg,wg⟩ := glue_ok hl' hr' hp hk H
    refine ⟨hg,?_⟩
    have hh : rebaseRate H s.depth + 2 ≤ perNode H s.depth := by unfold perNode; omega
    simp only [assemble,Tree.nodes,Nat.mul_add,Nat.mul_one]
    omega

end Jumps
end DynamicLIS
