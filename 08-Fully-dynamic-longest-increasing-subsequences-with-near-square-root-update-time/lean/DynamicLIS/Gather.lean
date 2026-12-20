module

public import DynamicLIS.Bundle

@[expose] public section

/-! Suffix aggregation and one replacement in the static scan.
The helper recurrences count a frame per visited node, including
allocated count nodes. Every other frame here uses bounded local work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def gather (zero : Counts) (p : Cut α) : Bundle α → Paid Counts
  | .nil _ => .unit zero
  | .tip x c => .unit (if p.test x then zero else c)
  | .fork x l r _ =>
    if p.test x then (gather zero p r).map id
    else
      let a := gather zero p l
      let b := combine a.val r.root 0
      ⟨b.val,a.work+b.work+1⟩

theorem gather_ok {s : Tree α β} {w : List α} {v : Bundle α} {o : Counts}
    (hz : Encodes s o []) (hs : Sound s w v) (p : Cut α) :
    Brief s w (above p v.keys) (gather o p v).val ∧
    (gather o p v).work ≤ (s.depth+2)*v.depth + 1 := by
  induction hs with
  | nil => exact ⟨Brief.zero hz _,by simp [gather,Paid.unit,Bundle.depth]⟩
  | @tip x c h =>
    refine ⟨?_,by simp [gather,Paid.unit,Bundle.depth]⟩
    simp only [gather,Paid.unit,above_cons,Bundle.keys]
    split
    · exact Brief.zero hz _
    · exact h
  | @fork x l r _ hp hl hr _ il ir =>
    have h₁ := Nat.mul_le_mul_left (s.depth+2) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (s.depth+2) (Nat.le_max_right l.depth r.depth)
    have wl := il.2
    have wr := ir.2
    rw [gather,Bundle.keys,Bundle.depth,Nat.mul_add,Nat.mul_one]
    split
    · rename_i hx
      rw [hp.above_left hx]
      exact ⟨ir.1,by simp only [Paid.map]; omega⟩
    · rename_i hx
      rw [hp.above_right hx]
      obtain ⟨hg,hw⟩ := il.1.join hr.brief (hp.sep.sub List.filter_sublist.subset (List.Subset.refl _))
      exact ⟨hg,by dsimp only; omega⟩

theorem gather_profile {s : Tree α β} {w : List α} {v : Bundle α} {o : Counts}
    (hz : Encodes s o []) (hs : Sound s w v) (hk : w ⊆ v.keys) (p : Cut α) :
    Encodes s (gather o p v).val (profile w p) :=
  (gather_ok hz hs p).1.profile hk

def writeLeaf (x : α) (c : Counts) : Bundle α → Paid (Bundle α)
  | .nil q => .unit (.nil q)
  | .tip z _ => .unit (.tip z c)
  | .fork z l r _ =>
    if x < z then
      let a := writeLeaf x c l
      let b := combine a.val.root r.root 0
      ⟨.fork z a.val r b.val, a.work + b.work + 1⟩
    else
      let a := writeLeaf x c r
      let b := combine l.root a.val.root 0
      ⟨.fork z l a.val b.val, a.work + b.work + 1⟩

structure Mirror (v u : Bundle α) : Prop where
  keys : u.keys = v.keys
  depth : u.depth = v.depth
  nodes : u.nodes = v.nodes

theorem Mirror.refl (v : Bundle α) : Mirror v v := ⟨rfl,rfl,rfl⟩

theorem Mirror.trans {v t u : Bundle α} (a : Mirror v t) (b : Mirror t u) : Mirror v u :=
  ⟨b.keys.trans a.keys,b.depth.trans a.depth,b.nodes.trans a.nodes⟩

theorem Mirror.fork {x : α} {l r a b : Bundle α} {c d : Counts} (ha : Mirror l a)
    (hb : Mirror r b) : Mirror (.fork x l r c) (.fork x a b d) := by
  constructor
  · simp only [Bundle.keys,ha.keys,hb.keys]
  · simp only [Bundle.depth,ha.depth,hb.depth]
  · simp only [Bundle.nodes,ha.nodes,hb.nodes]

theorem writeLeaf_shape (x : α) (c : Counts) (v : Bundle α) : Mirror v (writeLeaf x c v).val := by
  induction v with
  | nil | tip => exact ⟨rfl,rfl,rfl⟩
  | fork _ _ _ _ il ir =>
    rw [writeLeaf]
    split
    · exact il.fork (Mirror.refl _)
    · exact (Mirror.refl _).fork ir

theorem writeLeaf_ok {s : Tree α β} {w : List α} {v : Bundle α} {c : Counts} {x : α}
    (hs : Sound s w v) (hx : x ∈ v.keys) (hc : Encodes s c (start x w)) :
    Sound s (x::w) (writeLeaf x c v).val ∧
    (writeLeaf x c v).work ≤ (s.depth+2)*v.depth + 1 := by
  induction hs with
  | nil => simp [Bundle.keys] at hx
  | @tip z _ _ =>
    have hh := List.mem_singleton.mp hx
    subst z
    exact ⟨.tip ⟨_,Group.singleton _ _,hc⟩,by simp [writeLeaf,Paid.unit,Bundle.depth]⟩
  | @fork z l r _ hp hl hr _ il ir =>
    have h₁ := Nat.mul_le_mul_left (s.depth+2) (Nat.le_max_left l.depth r.depth)
    have h₂ := Nat.mul_le_mul_left (s.depth+2) (Nat.le_max_right l.depth r.depth)
    rw [Bundle.keys,List.mem_append] at hx
    rw [writeLeaf,Bundle.depth,Nat.mul_add,Nat.mul_one]
    split
    · rename_i hxz
      obtain ⟨ha,wa⟩ := il (hx.resolve_right (hp.left hxz))
      have hb := hr.outside (hp.left hxz)
      have p : Pivot z (writeLeaf x c l).val.keys r.keys := by
        rwa [(writeLeaf_shape _ _ _).keys]
      obtain ⟨hg,hw⟩ := ha.brief.join hb.brief p.sep
      exact ⟨.fork p ha hb hg,by dsimp only; omega⟩
    · rename_i hxz
      obtain ⟨hb,wb⟩ := ir (hx.resolve_left (hp.right hxz))
      have ha := hl.outside (hp.right hxz)
      have p : Pivot z l.keys (writeLeaf x c r).val.keys := by
        rwa [(writeLeaf_shape _ _ _).keys]
      obtain ⟨hg,hw⟩ := ha.brief.join hb.brief p.sep
      exact ⟨.fork p ha hb hg,by dsimp only; omega⟩

end Jumps
end DynamicLIS
