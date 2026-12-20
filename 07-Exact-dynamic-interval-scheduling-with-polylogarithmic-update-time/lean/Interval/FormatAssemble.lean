module

public import Interval.FormatPaths

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

local macro "check_path" : tactic => `(tactic|
  repeat' first
  | exact True.intro
  | exact quiet _ rfl rfl
  | exact tail_call _ rfl
  | exact same
  | exact rest
  | exact And.intro same (Or.inl same)
  | exact And.intro none (Or.inl rest)
  | exact And.intro none (Or.inr same)
  | split
  | dsimp only)

theorem op_first_path (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Delivers [] (op_first (τ:=τ) h n p a) := by
  unfold op_first
  check_path

theorem op_border_path (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_border (τ:=τ) h right n p) := by
  unfold op_border
  check_path

theorem op_meld_path (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Delivers [] (op_meld (τ:=τ) h k n p q) := by
  unfold op_meld
  check_path

theorem op_clip_path (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_clip (τ:=τ) h right k n p) := by
  unfold op_clip
  check_path

theorem op_merge_path (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Delivers [] (op_merge (τ:=τ) h k p q) := by
  unfold op_merge
  check_path

theorem op_dye_path (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Delivers [] (op_dye (τ:=τ) h right p v) := by
  unfold op_dye
  check_path

theorem op_spread_path (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Delivers [] (op_spread (τ:=τ) h k p q v) := by
  unfold op_spread
  check_path

theorem op_mask_path (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Delivers [] (op_mask (τ:=τ) h k p q) := by
  unfold op_mask
  check_path

theorem op_fuse_path (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Delivers [] (op_fuse (τ:=τ) h k p q) := by
  unfold op_fuse
  check_path

theorem op_slice_path (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Delivers [] (op_slice (τ:=τ) h right k s) := by
  unfold op_slice
  check_path

theorem op_assemble_path (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Delivers [] (op_assemble (τ:=τ) h m s) := by
  unfold op_assemble
  check_path

theorem op_point_path (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_point (τ:=τ) h x n p) := by
  unfold op_point
  check_path

theorem op_inverse_path (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Delivers [] (op_inverse (τ:=τ) h k z n p a) := by
  unfold op_inverse
  check_path

theorem op_suffix_path (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Delivers [] (op_suffix (τ:=τ) h x n p a) := by
  unfold op_suffix
  check_path

theorem op_prefixPart_path (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Delivers [] (op_prefixPart (τ:=τ) h x n p a) := by
  unfold op_prefixPart
  check_path

theorem op_span_path (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_span (τ:=τ) h x y n p) := by
  unfold op_span
  check_path

theorem op_locate_path (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Delivers [] (op_locate (τ:=τ) h x n p) := by
  unfold op_locate
  check_path

theorem op_earlier_path (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Delivers [] (op_earlier (τ:=τ) h y n p a) := by
  unfold op_earlier
  check_path

theorem op_tall_path (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Delivers [] (op_tall (τ:=τ) h p q) := by
  unfold op_tall
  check_path

theorem op_observe_path (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Delivers [] (op_observe (τ:=τ) h t s x) := by
  unfold op_observe
  check_path

theorem op_seek_path (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Delivers [] (op_seek (τ:=τ) h u k z) := by
  unfold op_seek
  check_path

theorem op_ask_path (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Delivers [] (op_ask (τ:=τ) h u a b i j) := by
  unfold op_ask
  check_path

theorem op_probe_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Delivers [] (op_probe (τ:=τ) h u v a b) := by
  unfold op_probe
  check_path

theorem op_both_path (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Delivers [] (op_both (τ:=τ) h u v c k z) := by
  unfold op_both
  check_path

theorem op_joinTest_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Delivers [] (op_joinTest (τ:=τ) h u v a b) := by
  unfold op_joinTest
  check_path

theorem op_changeTest_path (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Delivers [] (op_changeTest (τ:=τ) h u v old y a b) := by
  unfold op_changeTest
  check_path

theorem op_emit_path (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Delivers [] (op_emit (τ:=τ) h test n a b rest) := by
  unfold op_emit choose
  check_path

theorem op_send_path (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Delivers [] (op_send (τ:=τ) h a n p rest) := by
  unfold op_send
  check_path

theorem op_plan_path (d : Nat) (n : Nat) (xs : Commands τ) :
    Delivers [] (op_plan (τ:=τ) d n xs) := by
  unfold op_plan
  check_path

theorem op_compile_path (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Delivers [] (op_compile (τ:=τ) h s copy xs) := by
  unfold op_compile
  check_path

theorem op_repair_path (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Delivers [] (op_repair (τ:=τ) h w x s test yes) := by
  unfold op_repair
  check_path

theorem op_copy_path (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Delivers [] (op_copy (τ:=τ) g h m base) := by
  unfold op_copy
  check_path

theorem k_boundary_path (k : Point τ) (arg : Payload τ .border) :
    Delivers [] (k_boundary (τ:=τ) k arg) := by
  unfold k_boundary
  check_path

theorem k_balanceL_path (k : Point τ) (p : Ptr τ) (arg : Payload τ .rope) :
    Delivers [] (k_balanceL (τ:=τ) k p arg) := by
  unfold k_balanceL
  check_path

theorem k_balanceR_path (k : Point τ) (p : Ptr τ) (arg : Payload τ .rope) :
    Delivers [] (k_balanceR (τ:=τ) k p arg) := by
  unfold k_balanceR
  check_path

theorem k_increase_path (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_increase (τ:=τ) n arg) := by
  unfold k_increase
  check_path

theorem k_clipJoin_path (right : Bool) (k : Point τ) (p : Ptr τ) (arg : Payload τ .rope) :
    Delivers [] (k_clipJoin (τ:=τ) right k p arg) := by
  unfold k_clipJoin
  check_path

theorem k_seam_path (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (arg : Payload τ .first) :
    Delivers [] (k_seam (τ:=τ) h k p q arg) := by
  unfold k_seam
  check_path

theorem k_cross_path (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (arg : Payload τ .border) :
    Delivers [] (k_cross (τ:=τ) h p q n arg) := by
  unfold k_cross
  check_path

theorem k_trimmed_path (k : Point τ) (p : Ptr τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_trimmed (τ:=τ) k p n arg) := by
  unfold k_trimmed
  check_path

theorem k_fill_path (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (arg : Payload τ .border) :
    Delivers [] (k_fill (τ:=τ) h right p v arg) := by
  unfold k_fill
  check_path

theorem k_dyed_path (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_dyed (τ:=τ) right k v n arg) := by
  unfold k_dyed
  check_path

theorem k_coat_path (k : Point τ) (q : Two τ) (v : Value τ) (arg : Payload τ .rope) :
    Delivers [] (k_coat (τ:=τ) k q v arg) := by
  unfold k_coat
  check_path

theorem k_coated_path (k : Point τ) (p : Ptr τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_coated (τ:=τ) k p n arg) := by
  unfold k_coated
  check_path

theorem k_sampleMask_path (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (arg : Payload τ .first) :
    Delivers [] (k_sampleMask (τ:=τ) h k p q arg) := by
  unfold k_sampleMask
  check_path

theorem k_selected_path (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (arg : Payload τ .first) :
    Delivers [] (k_selected (τ:=τ) h k p q a n arg) := by
  unfold k_selected
  check_path

theorem k_fuseFull_path (k : Point τ) (p : Two τ) (q : Two τ) (arg : Payload τ .rope) :
    Delivers [] (k_fuseFull (τ:=τ) k p q arg) := by
  unfold k_fuseFull
  check_path

theorem k_fuseMask_path (full : Ptr τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_fuseMask (τ:=τ) full n arg) := by
  unfold k_fuseMask
  check_path

theorem k_sliceFull_path (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (arg : Payload τ .rope) :
    Delivers [] (k_sliceFull (τ:=τ) right k mask base arg) := by
  unfold k_sliceFull
  check_path

theorem k_sliceMask_path (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_sliceMask (τ:=τ) right k full base n arg) := by
  unfold k_sliceMask
  check_path

theorem k_sliceBase_path (mask : Ptr τ) (full : Ptr τ) (n : Nat) (arg : Payload τ .rope) :
    Delivers [] (k_sliceBase (τ:=τ) mask full n arg) := by
  unfold k_sliceBase
  check_path

theorem k_halfL_path (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (arg : Payload τ .source) :
    Delivers [] (k_halfL (τ:=τ) k l r s arg) := by
  unfold k_halfL
  check_path

theorem k_halfR_path (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (arg : Payload τ .source) :
    Delivers [] (k_halfR (τ:=τ) k l r left n arg) := by
  unfold k_halfR
  check_path

theorem k_assembledL_path (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (arg : Payload τ .panel) :
    Delivers [] (k_assembledL (τ:=τ) k r other n arg) := by
  unfold k_assembledL
  check_path

theorem k_assembledR_path (k : Point τ) (left : Two τ) (n : Nat) (arg : Payload τ .panel) :
    Delivers [] (k_assembledR (τ:=τ) k left n arg) := by
  unfold k_assembledR
  check_path

theorem k_united_path (n : Nat) (arg : Payload τ .panel) :
    Delivers [] (k_united (τ:=τ) n arg) := by
  unfold k_united
  check_path

theorem k_suffix_path (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (arg : Payload τ .tag) :
    Delivers [] (k_suffix (τ:=τ) h y n p arg) := by
  unfold k_suffix
  check_path

theorem k_pick_path (v : Tag τ) (arg : Payload τ .tag) :
    Delivers [] (k_pick (τ:=τ) v arg) := by
  unfold k_pick
  check_path

theorem k_firstHit_path (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (arg : Payload τ .maybe) :
    Delivers [] (k_firstHit (τ:=τ) h p q arg) := by
  unfold k_firstHit
  check_path

theorem k_isSome_path (arg : Payload τ .maybe) :
    Delivers [] (k_isSome (τ:=τ) arg) := by
  unfold k_isSome
  check_path

theorem k_atPoint_path (h : Heap τ) (s : Ptr τ) (x : Point τ) (arg : Payload τ .tag) :
    Delivers [] (k_atPoint (τ:=τ) h s x arg) := by
  unfold k_atPoint
  check_path

theorem k_atJob_path (x : Point τ) (arg : Payload τ .maybe) :
    Delivers [] (k_atJob (τ:=τ) x arg) := by
  unfold k_atJob
  check_path

theorem k_threshold_path (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (arg : Payload τ .key) :
    Delivers [] (k_threshold (τ:=τ) h s k z arg) := by
  unfold k_threshold
  check_path

theorem k_later_path (a : Point τ) (arg : Payload τ .key) :
    Delivers [] (k_later (τ:=τ) a arg) := by
  unfold k_later
  check_path

theorem k_filter_path (k : Point τ) (arg : Payload τ .maybe) :
    Delivers [] (k_filter (τ:=τ) k arg) := by
  unfold k_filter
  check_path

theorem k_last_path (arg : Payload τ .tag) :
    Delivers [] (k_last (τ:=τ) arg) := by
  unfold k_last
  check_path

theorem k_probeFirst_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (arg : Payload τ .value) :
    Delivers [] (k_probeFirst (τ:=τ) h u v a b arg) := by
  unfold k_probeFirst
  check_path

theorem k_probeSecond_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (arg : Payload τ .value) :
    Delivers [] (k_probeSecond (τ:=τ) h u v a b i arg) := by
  unfold k_probeSecond
  check_path

theorem k_probeHit_path (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (arg : Payload τ .maybe) :
    Delivers [] (k_probeHit (τ:=τ) h v x y arg) := by
  unfold k_probeHit
  check_path

theorem k_probeValue_path (arg : Payload τ .value) :
    Delivers [] (k_probeValue (τ:=τ) arg) := by
  unfold k_probeValue
  check_path

theorem k_probeL_path (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (arg : Payload τ .value) :
    Delivers [] (k_probeL (τ:=τ) h v x y arg) := by
  unfold k_probeL
  check_path

theorem k_probeR_path (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (arg : Payload τ .value) :
    Delivers [] (k_probeR (τ:=τ) h v x y i arg) := by
  unfold k_probeR
  check_path

theorem k_both_path (h : Heap τ) (u : Window τ) (c : Nat) (arg : Payload τ .key) :
    Delivers [] (k_both (τ:=τ) h u c arg) := by
  unfold k_both
  check_path

theorem k_joinL_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (arg : Payload τ .value) :
    Delivers [] (k_joinL (τ:=τ) h u v a b arg) := by
  unfold k_joinL
  check_path

theorem k_joinR_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (arg : Payload τ .value) :
    Delivers [] (k_joinR (τ:=τ) h u v a b l arg) := by
  unfold k_joinR
  check_path

theorem k_joinX_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (arg : Payload τ .value) :
    Delivers [] (k_joinX (τ:=τ) h u v a b l r arg) := by
  unfold k_joinX
  check_path

theorem k_joinY_path (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (arg : Payload τ .value) :
    Delivers [] (k_joinY (τ:=τ) h u v a b l r p arg) := by
  unfold k_joinY
  check_path

theorem k_joinHit_path (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (arg : Payload τ .maybe) :
    Delivers [] (k_joinHit (τ:=τ) h u v c s t arg) := by
  unfold k_joinHit
  check_path

theorem k_splitOn_path (arg : Payload τ .key) :
    Delivers [] (k_splitOn (τ:=τ) arg) := by
  unfold k_splitOn
  check_path

theorem k_changeL_path (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (arg : Payload τ .tag) :
    Delivers [] (k_changeL (τ:=τ) h u v old y a b arg) := by
  unfold k_changeL
  check_path

theorem k_changeR_path (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (arg : Payload τ .tag) :
    Delivers [] (k_changeR (τ:=τ) h u v old y a b l arg) := by
  unfold k_changeR
  check_path

theorem k_choice_path (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (arg : Payload τ .choice) :
    Delivers [] (k_choice (τ:=τ) h test n a b rest arg) := by
  unfold k_choice
  check_path

theorem k_emitR_path (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (arg : Payload τ .batch) :
    Delivers [] (k_emitR (τ:=τ) h test n a k arg) := by
  unfold k_emitR
  check_path

theorem k_emitL_path (r : Nat) (arg : Payload τ .batch) :
    Delivers [] (k_emitL (τ:=τ) r arg) := by
  unfold k_emitL
  check_path

theorem k_sendR_path (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (arg : Payload τ .batch) :
    Delivers [] (k_sendR (τ:=τ) h a n p arg) := by
  unfold k_sendR
  check_path

theorem k_sendL_path (r : Nat) (d : Nat) (arg : Payload τ .batch) :
    Delivers [] (k_sendL (τ:=τ) r d arg) := by
  unfold k_sendL
  check_path

theorem k_planL_path (d : Nat) (n : Nat) (arg : Payload τ .median) :
    Delivers [] (k_planL (τ:=τ) d n arg) := by
  unfold k_planL
  check_path

theorem k_planR_path (k : Point τ) (l : Plan τ) (d : Nat) (arg : Payload τ .median) :
    Delivers [] (k_planR (τ:=τ) k l d arg) := by
  unfold k_planR
  check_path

theorem k_planned_path (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (arg : Payload τ .median) :
    Delivers [] (k_planned (τ:=τ) h s copy time arg) := by
  unfold k_planned
  check_path

theorem k_compiled_path (copy : Bool) (time : Nat) (ticks : Nat) (arg : Payload τ .panel) :
    Delivers [] (k_compiled (τ:=τ) copy time ticks arg) := by
  unfold k_compiled
  check_path

theorem k_compile_path (h : Heap τ) (s : Sources τ) (copy : Bool) (arg : Payload τ .batch) :
    Delivers [] (k_compile (τ:=τ) h s copy arg) := by
  unfold k_compile
  check_path


end Format
end Engine
end Interval.Live
