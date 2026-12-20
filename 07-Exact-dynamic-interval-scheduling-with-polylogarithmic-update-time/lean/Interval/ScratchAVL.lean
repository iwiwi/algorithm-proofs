module

public import Interval.ScratchPolicy

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Scratch

macro "scratch_go" : tactic =>
  `(tactic| (all_goals first | exact entry1 | exact entry2))

macro "scratch_ret" : tactic =>
  `(tactic| (all_goals first | exact ret1 | exact ret2))

theorem plain {i o : Nat} (e : o ≤ i+4) : Change i 0 0 o 0 :=
  ⟨e,by omega,by omega⟩

macro "scratch_rest" : tactic =>
  `(tactic| (
    all_goals
      first
      | exact entry1
      | exact entry2
      | exact ret1
      | exact ret2
      | (refine plain ?_; simp (config := {failIfUnchanged := false}) only [Instr.space,Req.buffers,
          Frame.charge,Frame.buffers,resultCells,planCells,List.length_cons,List.length_nil,List.length_tail] <;> omega)
  ))

theorem op_first_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Start (τ:=τ) (.first h n p a) := by
  unfold Start
  rw [dispatch]
  unfold op_first
  repeat' split
  scratch_go

theorem op_border_ok (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.border h right n p) := by
  unfold Start
  rw [dispatch]
  unfold op_border
  repeat' split
  scratch_go

theorem op_meld_ok (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Start (τ:=τ) (.meld h k n p q) := by
  unfold Start
  rw [dispatch]
  unfold op_meld
  repeat' split
  scratch_go

theorem op_clip_ok (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.clip h right k n p) := by
  unfold Start
  rw [dispatch]
  unfold op_clip
  repeat' split
  scratch_go

theorem op_merge_ok (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Start (τ:=τ) (.merge h k p q) := by
  unfold Start
  rw [dispatch]
  unfold op_merge
  scratch_go

theorem op_dye_ok (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Start (τ:=τ) (.dye h right p v) := by
  unfold Start
  rw [dispatch]
  unfold op_dye
  scratch_go

theorem op_spread_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Start (τ:=τ) (.spread h k p q v) := by
  unfold Start
  rw [dispatch]
  unfold op_spread
  scratch_go

theorem op_mask_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Start (τ:=τ) (.mask h k p q) := by
  unfold Start
  rw [dispatch]
  unfold op_mask
  scratch_go

theorem op_fuse_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Start (τ:=τ) (.fuse h k p q) := by
  unfold Start
  rw [dispatch]
  unfold op_fuse
  scratch_go

theorem op_slice_ok (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Start (τ:=τ) (.slice h right k s) := by
  unfold Start
  rw [dispatch]
  unfold op_slice
  scratch_go

theorem op_assemble_ok (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Start (τ:=τ) (.assemble h m s) := by
  unfold Start
  rw [dispatch]
  unfold op_assemble
  cases m <;> scratch_rest

theorem k_boundary_ok (k : Point τ) (out : Payload τ .border) :
    Finish (τ:=τ) (.boundary k) out := by
  unfold Finish
  rw [resume]
  unfold k_boundary
  scratch_ret

theorem k_balanceL_ok (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.balanceL k p) out := by
  unfold Finish
  rw [resume]
  unfold k_balanceL
  scratch_ret

theorem k_balanceR_ok (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.balanceR k p) out := by
  unfold Finish
  rw [resume]
  unfold k_balanceR
  scratch_ret

theorem k_increase_ok (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.increase n) out := by
  unfold Finish
  rw [resume]
  unfold k_increase
  scratch_ret

theorem k_clipJoin_ok (right : Bool) (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.clipJoin right k p) out := by
  unfold Finish
  rw [resume]
  unfold k_clipJoin
  try dsimp only
  repeat' split
  scratch_ret

theorem k_seam_ok (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .first) :
    Finish (τ:=τ) (.seam h k p q) out := by
  unfold Finish
  rw [resume]
  unfold k_seam
  repeat' split
  scratch_ret

theorem k_cross_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (out : Payload τ .border) :
    Finish (τ:=τ) (.cross h p q n) out := by
  unfold Finish
  rw [resume]
  unfold k_cross
  repeat' split
  scratch_ret

theorem k_trimmed_ok (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.trimmed k p n) out := by
  unfold Finish
  rw [resume]
  unfold k_trimmed
  scratch_ret

theorem k_fill_ok (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (out : Payload τ .border) :
    Finish (τ:=τ) (.fill h right p v) out := by
  unfold Finish
  rw [resume]
  unfold k_fill
  repeat' split
  scratch_ret

theorem k_dyed_ok (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.dyed right k v n) out := by
  unfold Finish
  rw [resume]
  unfold k_dyed
  try dsimp only
  repeat' split
  scratch_ret

theorem k_coat_ok (k : Point τ) (q : Two τ) (v : Value τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.coat k q v) out := by
  unfold Finish
  rw [resume]
  unfold k_coat
  scratch_ret

theorem k_coated_ok (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.coated k p n) out := by
  unfold Finish
  rw [resume]
  unfold k_coated
  scratch_ret

theorem k_sampleMask_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .first) :
    Finish (τ:=τ) (.sampleMask h k p q) out := by
  unfold Finish
  rw [resume]
  unfold k_sampleMask
  scratch_ret

theorem k_selected_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (out : Payload τ .first) :
    Finish (τ:=τ) (.selected h k p q a n) out := by
  unfold Finish
  rw [resume]
  unfold k_selected
  dsimp only
  split <;> cases Rope.pick (Phys.edge h p.mask) out.1
  scratch_ret

theorem k_fuseFull_ok (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.fuseFull k p q) out := by
  unfold Finish
  rw [resume]
  unfold k_fuseFull
  scratch_ret

theorem k_fuseMask_ok (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.fuseMask full n) out := by
  unfold Finish
  rw [resume]
  unfold k_fuseMask
  scratch_ret

theorem k_sliceFull_ok (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (out : Payload τ .rope) :
    Finish (τ:=τ) (.sliceFull right k mask base) out := by
  unfold Finish
  rw [resume]
  unfold k_sliceFull
  scratch_ret

theorem k_sliceMask_ok (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.sliceMask right k full base n) out := by
  unfold Finish
  rw [resume]
  unfold k_sliceMask
  scratch_ret

theorem k_sliceBase_ok (mask : Ptr τ) (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish (τ:=τ) (.sliceBase mask full n) out := by
  unfold Finish
  rw [resume]
  unfold k_sliceBase
  scratch_ret

theorem k_halfL_ok (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (out : Payload τ .source) :
    Finish (τ:=τ) (.halfL k l r s) out := by
  unfold Finish
  rw [resume]
  unfold k_halfL
  scratch_rest

theorem k_halfR_ok (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (out : Payload τ .source) :
    Finish (τ:=τ) (.halfR k l r left n) out := by
  unfold Finish
  rw [resume]
  unfold k_halfR
  scratch_rest

theorem k_assembledL_ok (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (out : Payload τ .panel) :
    Finish (τ:=τ) (.assembledL k r other n) out := by
  unfold Finish
  rw [resume]
  unfold k_assembledL
  scratch_rest

theorem k_assembledR_ok (k : Point τ) (left : Two τ) (n : Nat) (out : Payload τ .panel) :
    Finish (τ:=τ) (.assembledR k left n) out := by
  unfold Finish
  rw [resume]
  unfold k_assembledR
  scratch_ret

theorem k_united_ok (n : Nat) (out : Payload τ .panel) :
    Finish (τ:=τ) (.united n) out := by
  unfold Finish
  rw [resume]
  unfold k_united
  scratch_ret

end Scratch
end Engine
end Interval.Live
