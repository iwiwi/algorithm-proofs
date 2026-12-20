module

public import Interval.HostAVL

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

theorem op_point_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.point h x n p) := by
  apply openReq
  rw [dispatch]
  unfold op_point
  repeat' split
  host_flat

theorem op_inverse_ok (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Starts (τ:=τ) (.inverse h k z n p a) := by
  apply openReq
  rw [dispatch]
  unfold op_inverse
  repeat' split
  host_flat

theorem op_suffix_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Starts (τ:=τ) (.suffix h x n p a) := by
  apply openReq
  rw [dispatch]
  unfold op_suffix
  repeat' split
  host_flat

theorem op_prefixPart_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Starts (τ:=τ) (.prefixPart h x n p a) := by
  apply openReq
  rw [dispatch]
  unfold op_prefixPart
  repeat' split
  host_flat

theorem op_span_ok (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.span h x y n p) := by
  apply openReq
  rw [dispatch]
  unfold op_span
  repeat' split
  host_flat

theorem op_locate_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Starts (τ:=τ) (.locate h x n p) := by
  apply openReq
  rw [dispatch]
  unfold op_locate
  repeat' split
  host_flat

theorem op_earlier_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Starts (τ:=τ) (.earlier h y n p a) := by
  apply openReq
  rw [dispatch]
  unfold op_earlier
  repeat' split
  host_flat

theorem op_tall_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Starts (τ:=τ) (.tall h p q) := by
  apply openReq
  rw [dispatch]
  unfold op_tall
  host_flat

theorem op_observe_ok (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Starts (τ:=τ) (.observe h t s x) := by
  apply openReq
  rw [dispatch]
  unfold op_observe
  host_flat

theorem op_seek_ok (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Starts (τ:=τ) (.seek h u k z) := by
  apply openReq
  rw [dispatch]
  unfold op_seek
  repeat' split
  host_flat

theorem op_ask_ok (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Starts (τ:=τ) (.ask h u a b i j) := by
  apply openReq
  rw [dispatch]
  unfold op_ask
  repeat' split
  host_flat

theorem op_probe_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Starts (τ:=τ) (.probe h u v a b) := by
  apply openReq
  rw [dispatch]
  unfold op_probe
  host_flat

theorem op_both_ok (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Starts (τ:=τ) (.both h u v c k z) := by
  apply openReq
  rw [dispatch]
  unfold op_both
  host_flat

theorem op_joinTest_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Starts (τ:=τ) (.joinTest h u v a b) := by
  apply openReq
  rw [dispatch]
  unfold op_joinTest
  host_flat

theorem op_changeTest_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Starts (τ:=τ) (.changeTest h u v old y a b) := by
  apply openReq
  rw [dispatch]
  unfold op_changeTest
  host_flat

theorem op_emit_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Starts (τ:=τ) (.emit h test n a b rest) := by
  apply openReq
  rw [dispatch]
  unfold op_emit
  unfold choose
  repeat' split
  host_flat

theorem op_send_ok (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Starts (τ:=τ) (.send h a n p rest) := by
  apply openReq
  rw [dispatch]
  unfold op_send
  repeat' split
  host_flat

theorem op_plan_ok (d : Nat) (n : Nat) (xs : Commands τ) :
    Starts (τ:=τ) (.plan d n xs) := by
  apply openReq
  rw [dispatch]
  unfold op_plan
  repeat' split
  host_flat

theorem op_compile_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Starts (τ:=τ) (.compile h s copy xs) := by
  apply openReq
  rw [dispatch]
  unfold op_compile
  host_flat

theorem op_repair_ok (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Starts (τ:=τ) (.repair h w x s test yes) := by
  apply openReq
  rw [dispatch]
  unfold op_repair
  repeat' split
  host_flat

theorem op_copy_ok (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Starts (τ:=τ) (.copy g h m base) := by
  apply openReq
  rw [dispatch]
  unfold op_copy
  repeat' split
  host_flat

theorem k_suffix_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .tag) :
    Returns (τ:=τ) (.suffix h y n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_suffix
  host_flat

theorem k_pick_ok (v : Tag τ) (out : Payload τ .tag) :
    Returns (τ:=τ) (.pick v) out := by
  apply resumeAt
  rw [resume]
  unfold k_pick
  host_flat

theorem k_firstHit_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .maybe) :
    Returns (τ:=τ) (.firstHit h p q) out := by
  apply resumeAt
  rw [resume]
  unfold k_firstHit
  repeat' split
  host_flat

theorem k_isSome_ok (out : Payload τ .maybe) :
    Returns (τ:=τ) (.isSome) out := by
  apply resumeAt
  rw [resume]
  unfold k_isSome
  host_flat

theorem k_atPoint_ok (h : Heap τ) (s : Ptr τ) (x : Point τ) (out : Payload τ .tag) :
    Returns (τ:=τ) (.atPoint h s x) out := by
  apply resumeAt
  rw [resume]
  unfold k_atPoint
  repeat' split
  host_flat

theorem k_atJob_ok (x : Point τ) (out : Payload τ .maybe) :
    Returns (τ:=τ) (.atJob x) out := by
  apply resumeAt
  rw [resume]
  unfold k_atJob
  repeat' split
  host_flat

theorem k_threshold_ok (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (out : Payload τ .key) :
    Returns (τ:=τ) (.threshold h s k z) out := by
  apply resumeAt
  rw [resume]
  unfold k_threshold
  repeat' split
  host_flat

theorem k_later_ok (a : Point τ) (out : Payload τ .key) :
    Returns (τ:=τ) (.later a) out := by
  apply resumeAt
  rw [resume]
  unfold k_later
  host_flat

theorem k_filter_ok (k : Point τ) (out : Payload τ .maybe) :
    Returns (τ:=τ) (.filter k) out := by
  apply resumeAt
  rw [resume]
  unfold k_filter
  host_flat

theorem k_last_ok (out : Payload τ .tag) :
    Returns (τ:=τ) (.last) out := by
  apply resumeAt
  rw [resume]
  unfold k_last
  host_flat

theorem k_probeFirst_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.probeFirst h u v a b) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeFirst
  host_flat

theorem k_probeSecond_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.probeSecond h u v a b i) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeSecond
  host_flat

theorem k_probeHit_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .maybe) :
    Returns (τ:=τ) (.probeHit h v x y) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeHit
  repeat' split
  host_flat

theorem k_probeValue_ok (out : Payload τ .value) :
    Returns (τ:=τ) (.probeValue) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeValue
  host_flat

theorem k_probeL_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.probeL h v x y) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeL
  host_flat

theorem k_probeR_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.probeR h v x y i) out := by
  apply resumeAt
  rw [resume]
  unfold k_probeR
  host_flat

theorem k_both_ok (h : Heap τ) (u : Window τ) (c : Nat) (out : Payload τ .key) :
    Returns (τ:=τ) (.both h u c) out := by
  apply resumeAt
  rw [resume]
  unfold k_both
  host_flat

theorem k_joinL_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.joinL h u v a b) out := by
  apply resumeAt
  rw [resume]
  unfold k_joinL
  host_flat

theorem k_joinR_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.joinR h u v a b l) out := by
  apply resumeAt
  rw [resume]
  unfold k_joinR
  repeat' split
  host_flat

theorem k_joinX_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.joinX h u v a b l r) out := by
  apply resumeAt
  rw [resume]
  unfold k_joinX
  host_flat

theorem k_joinY_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (out : Payload τ .value) :
    Returns (τ:=τ) (.joinY h u v a b l r p) out := by
  apply resumeAt
  rw [resume]
  unfold k_joinY
  try dsimp only
  repeat' split
  host_flat

theorem k_joinHit_ok (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (out : Payload τ .maybe) :
    Returns (τ:=τ) (.joinHit h u v c s t) out := by
  apply resumeAt
  rw [resume]
  unfold k_joinHit
  repeat' split
  host_flat

theorem k_splitOn_ok (out : Payload τ .key) :
    Returns (τ:=τ) (.splitOn) out := by
  apply resumeAt
  rw [resume]
  unfold k_splitOn
  host_flat

theorem k_changeL_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (out : Payload τ .tag) :
    Returns (τ:=τ) (.changeL h u v old y a b) out := by
  apply resumeAt
  rw [resume]
  unfold k_changeL
  host_flat

theorem k_changeR_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .tag) :
    Returns (τ:=τ) (.changeR h u v old y a b l) out := by
  apply resumeAt
  rw [resume]
  unfold k_changeR
  try dsimp only
  repeat' split
  host_flat

theorem k_choice_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (out : Payload τ .choice) :
    Returns (τ:=τ) (.choice h test n a b rest) out := by
  apply resumeAt
  rw [resume]
  unfold k_choice
  repeat' split
  host_flat

theorem k_emitR_ok (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (out : Payload τ .batch) :
    Returns (τ:=τ) (.emitR h test n a k) out := by
  apply resumeAt
  rw [resume]
  unfold k_emitR
  host_flat

theorem k_emitL_ok (r : Nat) (out : Payload τ .batch) :
    Returns (τ:=τ) (.emitL r) out := by
  apply resumeAt
  rw [resume]
  unfold k_emitL
  host_flat

theorem k_sendR_ok (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .batch) :
    Returns (τ:=τ) (.sendR h a n p) out := by
  apply resumeAt
  rw [resume]
  unfold k_sendR
  host_flat

theorem k_sendL_ok (r : Nat) (d : Nat) (out : Payload τ .batch) :
    Returns (τ:=τ) (.sendL r d) out := by
  apply resumeAt
  rw [resume]
  unfold k_sendL
  host_flat

theorem k_planL_ok (d : Nat) (n : Nat) (out : Payload τ .median) :
    Returns (τ:=τ) (.planL d n) out := by
  apply resumeAt
  rw [resume]
  unfold k_planL
  host_flat

theorem k_planR_ok (k : Point τ) (l : Plan τ) (d : Nat) (out : Payload τ .median) :
    Returns (τ:=τ) (.planR k l d) out := by
  apply resumeAt
  rw [resume]
  unfold k_planR
  host_flat

theorem k_planned_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (out : Payload τ .median) :
    Returns (τ:=τ) (.planned h s copy time) out := by
  apply resumeAt
  rw [resume]
  unfold k_planned
  host_flat

theorem k_compiled_ok (copy : Bool) (time : Nat) (ticks : Nat) (out : Payload τ .panel) :
    Returns (τ:=τ) (.compiled copy time ticks) out := by
  apply resumeAt
  rw [resume]
  unfold k_compiled
  try dsimp only
  repeat' split
  host_flat

theorem k_compile_ok (h : Heap τ) (s : Sources τ) (copy : Bool) (out : Payload τ .batch) :
    Returns (τ:=τ) (.compile h s copy) out := by
  apply resumeAt
  rw [resume]
  unfold k_compile
  host_flat

end Host
end Engine
end Interval.Live
