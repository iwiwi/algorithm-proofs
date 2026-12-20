module

public import DynamicLIS.Gather

@[expose] public section

/-! The complete charged construction of a block's static range oracle.
An arbitrary upper cap costs one prefix search after row extraction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def sweep (s : Tree α β) (o : Counts) (v : Bundle α) : List α → Paid (Bundle α)
  | [] => .unit v
  | x::w =>
    let a := sweep s o v w
    let b := gather o (.le x) a.val
    let c := bump x 1 s b.val
    let d := writeLeaf x c.val a.val
    ⟨d.val,a.work + b.work + c.work + d.work + 1⟩

theorem sweep_shape (s : Tree α β) (o : Counts) (v : Bundle α) (w : List α) :
    Mirror v (sweep s o v w).val := by
  induction w with
  | nil => exact Mirror.refl _
  | cons _ _ ih => exact ih.trans (writeLeaf_shape _ _ _)

def rate (t d : Nat) := 2*((t+2)*d + 1) + t + 2

theorem sweep_ok {s : Tree α β} {o : Counts} {v : Bundle α} {w : List α}
    (hz : Encodes s o []) (hs : Sound s [] v) (hk : w ⊆ v.keys) (hw : w ⊆ s.keys) :
    Sound s w (sweep s o v w).val ∧ (sweep s o v w).work ≤ rate s.depth v.depth*w.length + 1 := by
  induction w with
  | nil => exact ⟨hs,by simp [sweep,Paid.unit]⟩
  | cons x w ih =>
    obtain ⟨hx,hk⟩ := List.cons_subset.mp hk
    obtain ⟨hy,hw⟩ := List.cons_subset.mp hw
    obtain ⟨ha,wa⟩ := ih hk hw
    have hm := sweep_shape s o v w
    have hx' : x ∈ (sweep s o v w).val.keys := hm.keys.symm ▸ hx
    have hk' : w ⊆ (sweep s o v w).val.keys := hm.keys.symm ▸ hk
    obtain ⟨hb,wb⟩ := gather_ok hz ha (.le x)
    have hv := hb.profile hk'
    have wc := (bump_ok 1 hv.align hy).work
    obtain ⟨hd,wd⟩ := writeLeaf_ok ha hx' (hv.cons hy)
    rw [hm.depth] at wb wd
    rw [sweep,List.length_cons,Nat.mul_succ]
    refine ⟨hd,?_⟩
    dsimp only
    unfold rate at *
    omega

/-- The axis can be created by blank. Its all-zero curve and the
    initial blank bundle are built by two traversals of that shape. -/
def precompute (s : STree α) (w : List α) : Paid (Bundle α) :=
  let o := zeros s
  let a := sweep s o (blankBundle o s) w
  ⟨a.val,2*s.nodes + a.work + 1⟩

structure Computed (s : STree α) (w : List α) (v : Paid (Bundle α)) : Prop where
  ok : Sound s w v.val
  keys : v.val.keys = s.keys
  depth : v.val.depth = s.depth
  work : v.work ≤ 2*s.nodes + rate s.depth s.depth*w.length + 2

theorem precompute_ok {s : STree α} {w : List α} (hs : Static [] s) (hw : w ⊆ s.keys) :
    Computed s w (precompute s w) := by
  have hz := zeros_ok hs
  have hk : w ⊆ (blankBundle (zeros s) s).keys := by rwa [blank_keys]
  obtain ⟨ha,wa⟩ := sweep_ok hz (blank_sound hz hs) hk hw
  have hm := sweep_shape s (zeros s) (blankBundle (zeros s) s) w
  rw [blank_depth] at wa
  exact ⟨ha,hm.keys.trans (blank_keys _ _),hm.depth.trans (blank_depth _ _),
    by simp only [precompute]; omega⟩

theorem extract_ok {s : STree α} {w : List α} (hs : Static [] s) (hw : w ⊆ s.keys)
    (x : α) :
    let a := gather (zeros s) (.lt x) (precompute s w).val
    Encodes s a.val (row w x) ∧ a.work ≤ (s.depth+2)*s.depth + 1 := by
  have h := precompute_ok hs hw
  obtain ⟨hg,wa⟩ := gather_ok (zeros_ok hs) h.ok (.lt x)
  rw [h.depth] at wa
  exact ⟨hg.profile (h.keys.symm ▸ hw),wa⟩

end Jumps
end DynamicLIS
