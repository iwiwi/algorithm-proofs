module

public import Interval.CensusAssign

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

theorem op_first_move (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Move (request (τ:=τ) (.first h n p a)) (head (op_first (τ:=τ) h n p a)) 0 := by
  unfold op_first
  repeat' split
  all_goals exact same (blank τ)

theorem op_border_move (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.border h right n p)) (head (op_border (τ:=τ) h right n p)) 0 := by
  unfold op_border
  repeat' split
  all_goals exact same (blank τ)

theorem op_meld_move (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Move (request (τ:=τ) (.meld h k n p q)) (head (op_meld (τ:=τ) h k n p q)) 0 := by
  unfold op_meld
  repeat' split
  all_goals exact same (blank τ)

theorem op_clip_move (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.clip h right k n p)) (head (op_clip (τ:=τ) h right k n p)) 0 := by
  unfold op_clip
  repeat' split
  all_goals exact same (blank τ)

theorem op_merge_move (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Move (request (τ:=τ) (.merge h k p q)) (head (op_merge (τ:=τ) h k p q)) 0 := by
  unfold op_merge
  all_goals exact same (blank τ)

theorem op_dye_move (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Move (request (τ:=τ) (.dye h right p v)) (head (op_dye (τ:=τ) h right p v)) 0 := by
  unfold op_dye
  all_goals exact same (blank τ)

theorem op_spread_move (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Move (request (τ:=τ) (.spread h k p q v)) (head (op_spread (τ:=τ) h k p q v)) 0 := by
  unfold op_spread
  all_goals exact same (blank τ)

theorem op_mask_move (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Move (request (τ:=τ) (.mask h k p q)) (head (op_mask (τ:=τ) h k p q)) 0 := by
  unfold op_mask
  all_goals exact same (blank τ)

theorem op_fuse_move (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Move (request (τ:=τ) (.fuse h k p q)) (head (op_fuse (τ:=τ) h k p q)) 0 := by
  unfold op_fuse
  all_goals exact same (blank τ)

theorem op_slice_move (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Move (request (τ:=τ) (.slice h right k s)) (head (op_slice (τ:=τ) h right k s)) 0 := by
  unfold op_slice
  all_goals exact same (blank τ)

theorem op_assemble_move (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Move (request (τ:=τ) (.assemble h m s)) (head (op_assemble (τ:=τ) h m s)) 0 := by
  unfold op_assemble
  repeat' split
  all_goals exact same (blank τ)

theorem op_point_move (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.point h x n p)) (head (op_point (τ:=τ) h x n p)) 0 := by
  unfold op_point
  repeat' split
  all_goals exact same (blank τ)

theorem op_inverse_move (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Move (request (τ:=τ) (.inverse h k z n p a)) (head (op_inverse (τ:=τ) h k z n p a)) 0 := by
  unfold op_inverse
  repeat' split
  all_goals exact same (blank τ)

theorem op_suffix_move (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Move (request (τ:=τ) (.suffix h x n p a)) (head (op_suffix (τ:=τ) h x n p a)) 0 := by
  unfold op_suffix
  repeat' split
  all_goals exact same (blank τ)

theorem op_prefixPart_move (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Move (request (τ:=τ) (.prefixPart h x n p a)) (head (op_prefixPart (τ:=τ) h x n p a)) 0 := by
  unfold op_prefixPart
  repeat' split
  all_goals exact same (blank τ)

theorem op_span_move (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.span h x y n p)) (head (op_span (τ:=τ) h x y n p)) 0 := by
  unfold op_span
  repeat' split
  all_goals exact same (blank τ)

theorem op_locate_move (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Move (request (τ:=τ) (.locate h x n p)) (head (op_locate (τ:=τ) h x n p)) 0 := by
  unfold op_locate
  repeat' split
  all_goals exact same (blank τ)

theorem op_earlier_move (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Move (request (τ:=τ) (.earlier h y n p a)) (head (op_earlier (τ:=τ) h y n p a)) 0 := by
  unfold op_earlier
  repeat' split
  all_goals exact same (blank τ)

theorem op_tall_move (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Move (request (τ:=τ) (.tall h p q)) (head (op_tall (τ:=τ) h p q)) 0 := by
  unfold op_tall
  all_goals exact same (blank τ)

theorem op_observe_move (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Move (request (τ:=τ) (.observe h t s x)) (head (op_observe (τ:=τ) h t s x)) 0 := by
  unfold op_observe
  all_goals exact same (blank τ)

theorem op_seek_move (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Move (request (τ:=τ) (.seek h u k z)) (head (op_seek (τ:=τ) h u k z)) 0 := by
  unfold op_seek
  repeat' split
  all_goals exact same (blank τ)

theorem op_ask_move (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Move (request (τ:=τ) (.ask h u a b i j)) (head (op_ask (τ:=τ) h u a b i j)) 0 := by
  unfold op_ask
  repeat' split
  all_goals exact same (blank τ)

theorem op_probe_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Move (request (τ:=τ) (.probe h u v a b)) (head (op_probe (τ:=τ) h u v a b)) 0 := by
  unfold op_probe
  all_goals exact same (blank τ)

theorem op_both_move (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Move (request (τ:=τ) (.both h u v c k z)) (head (op_both (τ:=τ) h u v c k z)) 0 := by
  unfold op_both
  all_goals exact same (blank τ)

theorem op_joinTest_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Move (request (τ:=τ) (.joinTest h u v a b)) (head (op_joinTest (τ:=τ) h u v a b)) 0 := by
  unfold op_joinTest
  all_goals exact same (blank τ)

theorem op_changeTest_move (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Move (request (τ:=τ) (.changeTest h u v old y a b)) (head (op_changeTest (τ:=τ) h u v old y a b)) 0 := by
  unfold op_changeTest
  all_goals exact same (blank τ)

theorem op_emit_move (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Move (request (τ:=τ) (.emit h test n a b rest)) (head (op_emit (τ:=τ) h test n a b rest)) 0 := by
  unfold op_emit
  unfold choose
  repeat' split
  all_goals exact same (blank τ)

theorem op_send_move (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Move (request (τ:=τ) (.send h a n p rest)) (head (op_send (τ:=τ) h a n p rest)) 0 := by
  unfold op_send
  repeat' split
  all_goals exact same (blank τ)

theorem op_plan_move (d : Nat) (n : Nat) (xs : Commands τ) :
    Move (request (τ:=τ) (.plan d n xs)) (head (op_plan (τ:=τ) d n xs)) 0 := by
  unfold op_plan
  repeat' split
  all_goals exact same (blank τ)

theorem op_compile_move (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Move (request (τ:=τ) (.compile h s copy xs)) (head (op_compile (τ:=τ) h s copy xs)) 0 := by
  unfold op_compile
  all_goals exact same (blank τ)

theorem op_repair_move (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Move (request (τ:=τ) (.repair h w x s test yes)) (head (op_repair (τ:=τ) h w x s test yes)) 0 := by
  unfold op_repair
  repeat' split
  all_goals exact same (blank τ)

theorem op_copy_move (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Move (request (τ:=τ) (.copy g h m base)) (head (op_copy (τ:=τ) g h m base)) 0 := by
  unfold op_copy
  repeat' split
  all_goals exact same (blank τ)

theorem k_boundary_move (k : Point τ) (out : Payload τ .border) :
    Move ((result (τ:=τ) .border out).plus (frame (.boundary k))) (head (k_boundary (τ:=τ) k out)) 0 := by
  unfold k_boundary
  all_goals exact same (blank τ)

theorem k_balanceL_move (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.balanceL k p))) (head (k_balanceL (τ:=τ) k p out)) 0 := by
  unfold k_balanceL
  all_goals exact same (blank τ)

theorem k_balanceR_move (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.balanceR k p))) (head (k_balanceR (τ:=τ) k p out)) 0 := by
  unfold k_balanceR
  all_goals exact same (blank τ)

theorem k_increase_move (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.increase n))) (head (k_increase (τ:=τ) n out)) 0 := by
  unfold k_increase
  all_goals exact same (blank τ)

theorem k_clipJoin_move (right : Bool) (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.clipJoin right k p))) (head (k_clipJoin (τ:=τ) right k p out)) 0 := by
  unfold k_clipJoin
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem k_seam_move (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .first) :
    Move ((result (τ:=τ) .first out).plus (frame (.seam h k p q))) (head (k_seam (τ:=τ) h k p q out)) 0 := by
  unfold k_seam
  repeat' split
  all_goals exact same (blank τ)

theorem k_cross_move (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (out : Payload τ .border) :
    Move ((result (τ:=τ) .border out).plus (frame (.cross h p q n))) (head (k_cross (τ:=τ) h p q n out)) 0 := by
  unfold k_cross
  repeat' split
  all_goals exact same (blank τ)

theorem k_trimmed_move (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.trimmed k p n))) (head (k_trimmed (τ:=τ) k p n out)) 0 := by
  unfold k_trimmed
  all_goals exact same (blank τ)

theorem k_fill_move (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (out : Payload τ .border) :
    Move ((result (τ:=τ) .border out).plus (frame (.fill h right p v))) (head (k_fill (τ:=τ) h right p v out)) 0 := by
  unfold k_fill
  repeat' split
  all_goals exact same (blank τ)

theorem k_dyed_move (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.dyed right k v n))) (head (k_dyed (τ:=τ) right k v n out)) 0 := by
  unfold k_dyed
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem k_coat_move (k : Point τ) (q : Two τ) (v : Value τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.coat k q v))) (head (k_coat (τ:=τ) k q v out)) 0 := by
  unfold k_coat
  all_goals exact same (blank τ)

theorem k_coated_move (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.coated k p n))) (head (k_coated (τ:=τ) k p n out)) 0 := by
  unfold k_coated
  all_goals exact same (blank τ)

theorem k_sampleMask_move (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .first) :
    Move ((result (τ:=τ) .first out).plus (frame (.sampleMask h k p q))) (head (k_sampleMask (τ:=τ) h k p q out)) 0 := by
  unfold k_sampleMask
  all_goals exact same (blank τ)

theorem k_selected_move (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (out : Payload τ .first) :
    Move ((result (τ:=τ) .first out).plus (frame (.selected h k p q a n))) (head (k_selected (τ:=τ) h k p q a n out)) 0 := by
  unfold k_selected
  dsimp only
  split <;> cases Rope.pick (Phys.edge h p.mask) out.1
  all_goals exact same (blank τ)

theorem k_fuseFull_move (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.fuseFull k p q))) (head (k_fuseFull (τ:=τ) k p q out)) 0 := by
  unfold k_fuseFull
  all_goals exact same (blank τ)

theorem k_fuseMask_move (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.fuseMask full n))) (head (k_fuseMask (τ:=τ) full n out)) 0 := by
  unfold k_fuseMask
  all_goals exact same (blank τ)

theorem k_sliceFull_move (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.sliceFull right k mask base))) (head (k_sliceFull (τ:=τ) right k mask base out)) 0 := by
  unfold k_sliceFull
  all_goals exact same (blank τ)

theorem k_sliceMask_move (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.sliceMask right k full base n))) (head (k_sliceMask (τ:=τ) right k full base n out)) 0 := by
  unfold k_sliceMask
  all_goals exact same (blank τ)

theorem k_sliceBase_move (mask : Ptr τ) (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Move ((result (τ:=τ) .rope out).plus (frame (.sliceBase mask full n))) (head (k_sliceBase (τ:=τ) mask full n out)) 0 := by
  unfold k_sliceBase
  all_goals exact same (blank τ)

theorem k_halfL_move (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (out : Payload τ .source) :
    Move ((result (τ:=τ) .source out).plus (frame (.halfL k l r s))) (head (k_halfL (τ:=τ) k l r s out)) 0 := by
  unfold k_halfL
  all_goals exact same (blank τ)

theorem k_halfR_move (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (out : Payload τ .source) :
    Move ((result (τ:=τ) .source out).plus (frame (.halfR k l r left n))) (head (k_halfR (τ:=τ) k l r left n out)) 0 := by
  unfold k_halfR
  all_goals exact same (blank τ)

theorem k_assembledL_move (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (out : Payload τ .panel) :
    Move ((result (τ:=τ) .panel out).plus (frame (.assembledL k r other n))) (head (k_assembledL (τ:=τ) k r other n out)) 0 := by
  unfold k_assembledL
  all_goals exact same (blank τ)

theorem k_assembledR_move (k : Point τ) (left : Two τ) (n : Nat) (out : Payload τ .panel) :
    Move ((result (τ:=τ) .panel out).plus (frame (.assembledR k left n))) (head (k_assembledR (τ:=τ) k left n out)) 0 := by
  unfold k_assembledR
  all_goals exact same (blank τ)

theorem k_united_move (n : Nat) (out : Payload τ .panel) :
    Move ((result (τ:=τ) .panel out).plus (frame (.united n))) (head (k_united (τ:=τ) n out)) 0 := by
  unfold k_united
  all_goals exact same (blank τ)

theorem k_suffix_move (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.suffix h y n p))) (head (k_suffix (τ:=τ) h y n p out)) 0 := by
  unfold k_suffix
  all_goals exact same (blank τ)

theorem k_pick_move (v : Tag τ) (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.pick v))) (head (k_pick (τ:=τ) v out)) 0 := by
  unfold k_pick
  all_goals exact same (blank τ)

theorem k_firstHit_move (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.firstHit h p q))) (head (k_firstHit (τ:=τ) h p q out)) 0 := by
  unfold k_firstHit
  repeat' split
  all_goals exact same (blank τ)

theorem k_isSome_move (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.isSome))) (head (k_isSome (τ:=τ) out)) 0 := by
  unfold k_isSome
  all_goals exact same (blank τ)

theorem k_atPoint_move (h : Heap τ) (s : Ptr τ) (x : Point τ) (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.atPoint h s x))) (head (k_atPoint (τ:=τ) h s x out)) 0 := by
  unfold k_atPoint
  repeat' split
  all_goals exact same (blank τ)

theorem k_atJob_move (x : Point τ) (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.atJob x))) (head (k_atJob (τ:=τ) x out)) 0 := by
  unfold k_atJob
  repeat' split
  all_goals exact same (blank τ)

theorem k_threshold_move (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (out : Payload τ .key) :
    Move ((result (τ:=τ) .key out).plus (frame (.threshold h s k z))) (head (k_threshold (τ:=τ) h s k z out)) 0 := by
  unfold k_threshold
  repeat' split
  all_goals exact same (blank τ)

theorem k_later_move (a : Point τ) (out : Payload τ .key) :
    Move ((result (τ:=τ) .key out).plus (frame (.later a))) (head (k_later (τ:=τ) a out)) 0 := by
  unfold k_later
  all_goals exact same (blank τ)

theorem k_filter_move (k : Point τ) (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.filter k))) (head (k_filter (τ:=τ) k out)) 0 := by
  unfold k_filter
  all_goals exact same (blank τ)

theorem k_last_move (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.last))) (head (k_last (τ:=τ) out)) 0 := by
  unfold k_last
  all_goals exact same (blank τ)

theorem k_probeFirst_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.probeFirst h u v a b))) (head (k_probeFirst (τ:=τ) h u v a b out)) 0 := by
  unfold k_probeFirst
  all_goals exact same (blank τ)

theorem k_probeSecond_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.probeSecond h u v a b i))) (head (k_probeSecond (τ:=τ) h u v a b i out)) 0 := by
  unfold k_probeSecond
  all_goals exact same (blank τ)

theorem k_probeHit_move (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.probeHit h v x y))) (head (k_probeHit (τ:=τ) h v x y out)) 0 := by
  unfold k_probeHit
  repeat' split
  all_goals exact same (blank τ)

theorem k_probeValue_move (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.probeValue))) (head (k_probeValue (τ:=τ) out)) 0 := by
  unfold k_probeValue
  all_goals exact same (blank τ)

theorem k_probeL_move (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.probeL h v x y))) (head (k_probeL (τ:=τ) h v x y out)) 0 := by
  unfold k_probeL
  all_goals exact same (blank τ)

theorem k_probeR_move (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.probeR h v x y i))) (head (k_probeR (τ:=τ) h v x y i out)) 0 := by
  unfold k_probeR
  all_goals exact same (blank τ)

theorem k_both_move (h : Heap τ) (u : Window τ) (c : Nat) (out : Payload τ .key) :
    Move ((result (τ:=τ) .key out).plus (frame (.both h u c))) (head (k_both (τ:=τ) h u c out)) 0 := by
  unfold k_both
  all_goals exact same (blank τ)

theorem k_joinL_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.joinL h u v a b))) (head (k_joinL (τ:=τ) h u v a b out)) 0 := by
  unfold k_joinL
  all_goals exact same (blank τ)

theorem k_joinR_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.joinR h u v a b l))) (head (k_joinR (τ:=τ) h u v a b l out)) 0 := by
  unfold k_joinR
  repeat' split
  all_goals exact same (blank τ)

theorem k_joinX_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.joinX h u v a b l r))) (head (k_joinX (τ:=τ) h u v a b l r out)) 0 := by
  unfold k_joinX
  all_goals exact same (blank τ)

theorem k_joinY_move (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (out : Payload τ .value) :
    Move ((result (τ:=τ) .value out).plus (frame (.joinY h u v a b l r p))) (head (k_joinY (τ:=τ) h u v a b l r p out)) 0 := by
  unfold k_joinY
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem k_joinHit_move (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (out : Payload τ .maybe) :
    Move ((result (τ:=τ) .maybe out).plus (frame (.joinHit h u v c s t))) (head (k_joinHit (τ:=τ) h u v c s t out)) 0 := by
  unfold k_joinHit
  repeat' split
  all_goals exact same (blank τ)

theorem k_splitOn_move (out : Payload τ .key) :
    Move ((result (τ:=τ) .key out).plus (frame (.splitOn))) (head (k_splitOn (τ:=τ) out)) 0 := by
  unfold k_splitOn
  all_goals exact same (blank τ)

theorem k_changeL_move (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.changeL h u v old y a b))) (head (k_changeL (τ:=τ) h u v old y a b out)) 0 := by
  unfold k_changeL
  all_goals exact same (blank τ)

theorem k_changeR_move (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .tag) :
    Move ((result (τ:=τ) .tag out).plus (frame (.changeR h u v old y a b l))) (head (k_changeR (τ:=τ) h u v old y a b l out)) 0 := by
  unfold k_changeR
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem k_choice_move (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (out : Payload τ .choice) :
    Move ((result (τ:=τ) .choice out).plus (frame (.choice h test n a b rest))) (head (k_choice (τ:=τ) h test n a b rest out)) 0 := by
  unfold k_choice
  repeat' split
  all_goals exact same (blank τ)

theorem k_emitR_move (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (out : Payload τ .batch) :
    Move ((result (τ:=τ) .batch out).plus (frame (.emitR h test n a k))) (head (k_emitR (τ:=τ) h test n a k out)) 0 := by
  unfold k_emitR
  all_goals exact same (blank τ)

theorem k_emitL_move (r : Nat) (out : Payload τ .batch) :
    Move ((result (τ:=τ) .batch out).plus (frame (.emitL r))) (head (k_emitL (τ:=τ) r out)) 0 := by
  unfold k_emitL
  all_goals exact same (blank τ)

theorem k_sendR_move (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .batch) :
    Move ((result (τ:=τ) .batch out).plus (frame (.sendR h a n p))) (head (k_sendR (τ:=τ) h a n p out)) 0 := by
  unfold k_sendR
  all_goals exact same (blank τ)

theorem k_sendL_move (r : Nat) (d : Nat) (out : Payload τ .batch) :
    Move ((result (τ:=τ) .batch out).plus (frame (.sendL r d))) (head (k_sendL (τ:=τ) r d out)) 0 := by
  unfold k_sendL
  all_goals exact same (blank τ)

theorem k_planL_move (d : Nat) (n : Nat) (out : Payload τ .median) :
    Move ((result (τ:=τ) .median out).plus (frame (.planL d n))) (head (k_planL (τ:=τ) d n out)) 0 := by
  unfold k_planL
  all_goals exact same (blank τ)

theorem k_planR_move (k : Point τ) (l : Plan τ) (d : Nat) (out : Payload τ .median) :
    Move ((result (τ:=τ) .median out).plus (frame (.planR k l d))) (head (k_planR (τ:=τ) k l d out)) 0 := by
  unfold k_planR
  all_goals exact same (blank τ)

theorem k_planned_move (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (out : Payload τ .median) :
    Move ((result (τ:=τ) .median out).plus (frame (.planned h s copy time))) (head (k_planned (τ:=τ) h s copy time out)) 0 := by
  unfold k_planned
  all_goals exact same (blank τ)

theorem k_compiled_move (copy : Bool) (time : Nat) (ticks : Nat) (out : Payload τ .panel) :
    Move ((result (τ:=τ) .panel out).plus (frame (.compiled copy time ticks))) (head (k_compiled (τ:=τ) copy time ticks out)) 0 := by
  unfold k_compiled
  try dsimp only
  repeat' split
  all_goals exact same (blank τ)

theorem k_compile_move (h : Heap τ) (s : Sources τ) (copy : Bool) (out : Payload τ .batch) :
    Move ((result (τ:=τ) .batch out).plus (frame (.compile h s copy))) (head (k_compile (τ:=τ) h s copy out)) 0 := by
  unfold k_compile
  all_goals exact same (blank τ)


end Census
end Engine
end Interval.Live
