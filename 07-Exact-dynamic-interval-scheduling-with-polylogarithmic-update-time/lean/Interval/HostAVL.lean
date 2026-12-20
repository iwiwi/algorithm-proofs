module

public import Interval.HostRules

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

variable {a d : Port} {q : Req τ a} {k : Frame τ a d} {v : Payload τ a}

theorem openReq (h : Accounting (request q) (command (dispatch q)) (newEntry q) (clearEntry q)
    ∧ Safe (dispatch q)) : Starts q := ⟨h.1,h.2⟩

theorem resumeAt (h : Accounting ((result a v).add (frame k)) (command (resume k v))
    (newReturn k) 0 ∧ Safe (resume k v)) : Returns k v := ⟨h.1,h.2⟩

macro "host_flat" : tactic =>
  `(tactic| (
    all_goals first
      | exact ⟨unchanged noneDue,True.intro⟩
      | exact ⟨unchanged noneDue,True.intro,fun _ _ _ _ => True.intro⟩
  ))

theorem op_first_ok (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Starts (τ:=τ) (.first h n p a) := by
  apply openReq
  rw [dispatch]
  unfold op_first
  repeat' split
  host_flat

theorem op_border_ok (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.border h right n p) := by
  apply openReq
  rw [dispatch]
  unfold op_border
  repeat' split
  host_flat

theorem op_meld_ok (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Starts (τ:=τ) (.meld h k n p q) := by
  apply openReq
  rw [dispatch]
  unfold op_meld
  repeat' split
  host_flat

theorem op_clip_ok (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.clip h right k n p) := by
  apply openReq
  rw [dispatch]
  unfold op_clip
  repeat' split
  host_flat

theorem op_merge_ok (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Starts (τ:=τ) (.merge h k p q) := by
  apply openReq
  rw [dispatch]
  unfold op_merge
  host_flat

theorem op_dye_ok (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Starts (τ:=τ) (.dye h right p v) := by
  apply openReq
  rw [dispatch]
  unfold op_dye
  host_flat

theorem op_spread_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Starts (τ:=τ) (.spread h k p q v) := by
  apply openReq
  rw [dispatch]
  unfold op_spread
  host_flat

theorem op_mask_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Starts (τ:=τ) (.mask h k p q) := by
  apply openReq
  rw [dispatch]
  unfold op_mask
  host_flat

theorem op_fuse_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Starts (τ:=τ) (.fuse h k p q) := by
  apply openReq
  rw [dispatch]
  unfold op_fuse
  host_flat

theorem op_slice_ok (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Starts (τ:=τ) (.slice h right k s) := by
  apply openReq
  rw [dispatch]
  unfold op_slice
  host_flat

theorem op_assemble_ok (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Starts (τ:=τ) (.assemble h m s) := by
  apply openReq
  rw [dispatch]
  unfold op_assemble
  repeat' split
  host_flat

theorem k_boundary_ok (k : Point τ) (out : Payload τ .border) :
    Returns (τ:=τ) (.boundary k) out := by
  apply resumeAt
  rw [resume]
  unfold k_boundary
  host_flat

theorem k_balanceL_ok (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.balanceL k p) out := by
  apply resumeAt
  rw [resume]
  unfold k_balanceL
  host_flat

theorem k_balanceR_ok (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.balanceR k p) out := by
  apply resumeAt
  rw [resume]
  unfold k_balanceR
  host_flat

theorem k_increase_ok (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.increase n) out := by
  apply resumeAt
  rw [resume]
  unfold k_increase
  host_flat

theorem k_clipJoin_ok (right : Bool) (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.clipJoin right k p) out := by
  apply resumeAt
  rw [resume]
  unfold k_clipJoin
  try dsimp only
  repeat' split
  host_flat

theorem k_seam_ok (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .first) :
    Returns (τ:=τ) (.seam h k p q) out := by
  apply resumeAt
  rw [resume]
  unfold k_seam
  repeat' split
  host_flat

theorem k_cross_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (out : Payload τ .border) :
    Returns (τ:=τ) (.cross h p q n) out := by
  apply resumeAt
  rw [resume]
  unfold k_cross
  repeat' split
  host_flat

theorem k_trimmed_ok (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.trimmed k p n) out := by
  apply resumeAt
  rw [resume]
  unfold k_trimmed
  host_flat

theorem k_fill_ok (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (out : Payload τ .border) :
    Returns (τ:=τ) (.fill h right p v) out := by
  apply resumeAt
  rw [resume]
  unfold k_fill
  repeat' split
  host_flat

theorem k_dyed_ok (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.dyed right k v n) out := by
  apply resumeAt
  rw [resume]
  unfold k_dyed
  try dsimp only
  repeat' split
  host_flat

theorem k_coat_ok (k : Point τ) (q : Two τ) (v : Value τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.coat k q v) out := by
  apply resumeAt
  rw [resume]
  unfold k_coat
  host_flat

theorem k_coated_ok (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.coated k p n) out := by
  apply resumeAt
  rw [resume]
  unfold k_coated
  host_flat

theorem k_sampleMask_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .first) :
    Returns (τ:=τ) (.sampleMask h k p q) out := by
  apply resumeAt
  rw [resume]
  unfold k_sampleMask
  host_flat

theorem k_selected_ok (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (out : Payload τ .first) :
    Returns (τ:=τ) (.selected h k p q a n) out := by
  apply resumeAt
  rw [resume]
  unfold k_selected
  dsimp only
  split <;> cases Rope.pick (Phys.edge h p.mask) out.1
  host_flat

theorem k_fuseFull_ok (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.fuseFull k p q) out := by
  apply resumeAt
  rw [resume]
  unfold k_fuseFull
  host_flat

theorem k_fuseMask_ok (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.fuseMask full n) out := by
  apply resumeAt
  rw [resume]
  unfold k_fuseMask
  host_flat

theorem k_sliceFull_ok (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (out : Payload τ .rope) :
    Returns (τ:=τ) (.sliceFull right k mask base) out := by
  apply resumeAt
  rw [resume]
  unfold k_sliceFull
  host_flat

theorem k_sliceMask_ok (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.sliceMask right k full base n) out := by
  apply resumeAt
  rw [resume]
  unfold k_sliceMask
  host_flat

theorem k_sliceBase_ok (mask : Ptr τ) (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Returns (τ:=τ) (.sliceBase mask full n) out := by
  apply resumeAt
  rw [resume]
  unfold k_sliceBase
  host_flat

theorem k_halfL_ok (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (out : Payload τ .source) :
    Returns (τ:=τ) (.halfL k l r s) out := by
  apply resumeAt
  rw [resume]
  unfold k_halfL
  host_flat

theorem k_halfR_ok (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (out : Payload τ .source) :
    Returns (τ:=τ) (.halfR k l r left n) out := by
  apply resumeAt
  rw [resume]
  unfold k_halfR
  host_flat

theorem k_assembledL_ok (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (out : Payload τ .panel) :
    Returns (τ:=τ) (.assembledL k r other n) out := by
  apply resumeAt
  rw [resume]
  unfold k_assembledL
  host_flat

theorem k_assembledR_ok (k : Point τ) (left : Two τ) (n : Nat) (out : Payload τ .panel) :
    Returns (τ:=τ) (.assembledR k left n) out := by
  apply resumeAt
  rw [resume]
  unfold k_assembledR
  host_flat

theorem k_united_ok (n : Nat) (out : Payload τ .panel) :
    Returns (τ:=τ) (.united n) out := by
  apply resumeAt
  rw [resume]
  unfold k_united
  host_flat

end Host
end Engine
end Interval.Live
