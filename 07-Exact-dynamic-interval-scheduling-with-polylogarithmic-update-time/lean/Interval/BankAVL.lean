module

public import Interval.BankWrites

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem seeing {σ : Banks τ} {h : Heap τ} (e : h = σ.live) : Sees σ h :=
  e.symm ▸ sees_live σ

theorem op_first_safe (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Entry (τ:=τ) (.first h n p a) := by
  intro σ ok
  rw [dispatch]
  unfold op_first
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_border_safe (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.border h right n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_border
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem op_clip_safe (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.clip h right k n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_clip
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok True.intro

theorem op_merge_safe (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Entry (τ:=τ) (.merge h k p q) := by
  intro σ ok
  rw [dispatch]
  unfold op_merge
  change h = σ.live at ok
  apply same
  exact And.intro (seeing ok) ok

theorem op_dye_safe (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Entry (τ:=τ) (.dye h right p v) := by
  intro σ ok
  rw [dispatch]
  unfold op_dye
  change h = σ.live at ok
  apply same
  exact And.intro (seeing ok) ok

theorem op_spread_safe (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Entry (τ:=τ) (.spread h k p q v) := by
  intro σ ok
  rw [dispatch]
  unfold op_spread
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem op_mask_safe (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Entry (τ:=τ) (.mask h k p q) := by
  intro σ ok
  rw [dispatch]
  unfold op_mask
  change h = σ.live at ok
  apply same
  exact And.intro (seeing ok) ok

theorem op_fuse_safe (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Entry (τ:=τ) (.fuse h k p q) := by
  intro σ ok
  rw [dispatch]
  unfold op_fuse
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem op_slice_safe (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Entry (τ:=τ) (.slice h right k s) := by
  intro σ ok
  rw [dispatch]
  unfold op_slice
  change h = σ.live at ok
  apply same
  exact And.intro ok True.intro

theorem op_assemble_safe (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Entry (τ:=τ) (.assemble h m s) := by
  intro σ ok
  rw [dispatch]
  unfold op_assemble
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok True.intro

theorem k_boundary_safe (k : Point τ) :
    Return (τ:=τ) (.boundary k) := by
  intro σ out ok seen
  rw [resume]
  unfold k_boundary
  apply same
  exact True.intro

theorem k_increase_safe (n : Nat) :
    Return (τ:=τ) (.increase n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_increase
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_clipJoin_safe (right : Bool) (k : Point τ) (p : Ptr τ) :
    Return (τ:=τ) (.clipJoin right k p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_clipJoin
  change out.mem = σ.live at seen
  dsimp only
  apply same
  repeat' split
  all_goals exact And.intro seen True.intro

theorem k_seam_safe (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Return (τ:=τ) (.seam h k p q) := by
  intro σ out ok seen
  rw [resume]
  unfold k_seam
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact And.intro (seeing ok) ok | exact And.intro ok True.intro

theorem k_cross_safe (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.cross h p q n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_cross
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok True.intro

theorem k_trimmed_safe (k : Point τ) (p : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.trimmed k p n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_trimmed
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_fill_safe (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Return (τ:=τ) (.fill h right p v) := by
  intro σ out ok seen
  rw [resume]
  unfold k_fill
  change h = σ.live at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok True.intro

theorem k_dyed_safe (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) :
    Return (τ:=τ) (.dyed right k v n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_dyed
  change out.mem = σ.live at seen
  dsimp only
  apply same
  repeat' split
  all_goals exact And.intro seen True.intro

theorem k_coat_safe (k : Point τ) (q : Two τ) (v : Value τ) :
    Return (τ:=τ) (.coat k q v) := by
  intro σ out ok seen
  rw [resume]
  unfold k_coat
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_coated_safe (k : Point τ) (p : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.coated k p n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_coated
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_sampleMask_safe (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Return (τ:=τ) (.sampleMask h k p q) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sampleMask
  change h = σ.live at ok
  apply same
  exact And.intro (seeing ok) ok

theorem k_selected_safe (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) :
    Return (τ:=τ) (.selected h k p q a n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_selected
  dsimp only
  change h = σ.live at ok
  apply same
  split <;> cases Rope.pick (Phys.edge h p.mask) out.1 <;> exact And.intro ok True.intro

theorem k_fuseFull_safe (k : Point τ) (p : Two τ) (q : Two τ) :
    Return (τ:=τ) (.fuseFull k p q) := by
  intro σ out ok seen
  rw [resume]
  unfold k_fuseFull
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_fuseMask_safe (full : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.fuseMask full n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_fuseMask
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_sliceFull_safe (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) :
    Return (τ:=τ) (.sliceFull right k mask base) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sliceFull
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_sliceMask_safe (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.sliceMask right k full base n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sliceMask
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_sliceBase_safe (mask : Ptr τ) (full : Ptr τ) (n : Nat) :
    Return (τ:=τ) (.sliceBase mask full n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_sliceBase
  change out.mem = σ.live at seen
  apply same
  exact seen

theorem k_halfL_safe (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) :
    Return (τ:=τ) (.halfL k l r s) := by
  intro σ out ok seen
  rw [resume]
  unfold k_halfL
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_halfR_safe (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) :
    Return (τ:=τ) (.halfR k l r left n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_halfR
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_assembledL_safe (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) :
    Return (τ:=τ) (.assembledL k r other n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_assembledL
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_assembledR_safe (k : Point τ) (left : Two τ) (n : Nat) :
    Return (τ:=τ) (.assembledR k left n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_assembledR
  change out.mem = σ.live at seen
  apply same
  exact And.intro seen True.intro

theorem k_united_safe (n : Nat) :
    Return (τ:=τ) (.united n) := by
  intro σ out ok seen
  rw [resume]
  unfold k_united
  change out.mem = σ.live at seen
  apply same
  exact seen


theorem op_meld_safe (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Entry (τ:=τ) (.meld h k n p q) := by
  intro σ ok
  rw [dispatch]
  unfold op_meld
  change h = σ.live at ok
  repeat' split
  all_goals first
    | exact same (And.intro ok True.intro)
    | exact ⟨_,(fork_tail h k p q).shift rfl ok,rfl⟩

theorem k_balanceL_safe (k : Point τ) (p : Ptr τ) :
    Return (τ:=τ) (.balanceL k p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_balanceL
  change out.mem = σ.live at seen
  exact ⟨_,(balance_tail out.mem k p out.value).shift rfl seen,rfl⟩

theorem k_balanceR_safe (k : Point τ) (p : Ptr τ) :
    Return (τ:=τ) (.balanceR k p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_balanceR
  change out.mem = σ.live at seen
  exact ⟨_,(balance_tail out.mem k out.value p).shift rfl seen,rfl⟩

end Storage
end Engine
end Interval.Live
