module

public import Interval.CounterAVL

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

namespace Counter

theorem op_point_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.point h x n p) := by
  unfold Start
  rw [dispatch]
  unfold op_point
  repeat' split
  counter_close

theorem op_inverse_ok (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Start (τ:=τ) (.inverse h k z n p a) := by
  unfold Start
  rw [dispatch]
  unfold op_inverse
  repeat' split
  counter_close

theorem op_suffix_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Start (τ:=τ) (.suffix h x n p a) := by
  unfold Start
  rw [dispatch]
  unfold op_suffix
  repeat' split
  counter_close

theorem op_prefixPart_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Start (τ:=τ) (.prefixPart h x n p a) := by
  unfold Start
  rw [dispatch]
  unfold op_prefixPart
  repeat' split
  counter_close

theorem op_span_ok (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.span h x y n p) := by
  unfold Start
  rw [dispatch]
  unfold op_span
  repeat' split
  counter_close

theorem op_locate_ok (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Start (τ:=τ) (.locate h x n p) := by
  unfold Start
  rw [dispatch]
  unfold op_locate
  repeat' split
  counter_close

theorem op_earlier_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Start (τ:=τ) (.earlier h y n p a) := by
  unfold Start
  rw [dispatch]
  unfold op_earlier
  repeat' split
  counter_close

theorem op_tall_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Start (τ:=τ) (.tall h p q) := by
  unfold Start
  rw [dispatch]
  unfold op_tall
  counter_close

theorem op_observe_ok (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Start (τ:=τ) (.observe h t s x) := by
  unfold Start
  rw [dispatch]
  unfold op_observe
  counter_close

theorem op_seek_ok (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Start (τ:=τ) (.seek h u k z) := by
  unfold Start
  rw [dispatch]
  unfold op_seek
  repeat' split
  counter_close

theorem op_ask_ok (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Start (τ:=τ) (.ask h u a b i j) := by
  unfold Start
  rw [dispatch]
  unfold op_ask
  repeat' split
  counter_close

theorem op_probe_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Start (τ:=τ) (.probe h u v a b) := by
  unfold Start
  rw [dispatch]
  unfold op_probe
  counter_close

theorem op_both_ok (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Start (τ:=τ) (.both h u v c k z) := by
  unfold Start
  rw [dispatch]
  unfold op_both
  counter_close

theorem op_joinTest_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Start (τ:=τ) (.joinTest h u v a b) := by
  unfold Start
  rw [dispatch]
  unfold op_joinTest
  counter_close

theorem op_changeTest_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Start (τ:=τ) (.changeTest h u v old y a b) := by
  unfold Start
  rw [dispatch]
  unfold op_changeTest
  counter_close

theorem k_suffix_ok (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .tag) :
    Finish (τ:=τ) (.suffix h y n p) out := by
  unfold Finish
  rw [resume]
  unfold k_suffix
  counter_close

theorem k_pick_ok (v : Tag τ) (out : Payload τ .tag) :
    Finish (τ:=τ) (.pick v) out := by
  unfold Finish
  rw [resume]
  unfold k_pick
  counter_close

theorem k_firstHit_ok (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .maybe) :
    Finish (τ:=τ) (.firstHit h p q) out := by
  unfold Finish
  rw [resume]
  unfold k_firstHit
  repeat' split
  counter_close

theorem k_isSome_ok (out : Payload τ .maybe) :
    Finish (τ:=τ) (.isSome) out := by
  unfold Finish
  rw [resume]
  unfold k_isSome
  counter_close

theorem k_atPoint_ok (h : Heap τ) (s : Ptr τ) (x : Point τ) (out : Payload τ .tag) :
    Finish (τ:=τ) (.atPoint h s x) out := by
  unfold Finish
  rw [resume]
  unfold k_atPoint
  repeat' split
  counter_close

theorem k_atJob_ok (x : Point τ) (out : Payload τ .maybe) :
    Finish (τ:=τ) (.atJob x) out := by
  unfold Finish
  rw [resume]
  unfold k_atJob
  repeat' split
  counter_close

theorem k_threshold_ok (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (out : Payload τ .key) :
    Finish (τ:=τ) (.threshold h s k z) out := by
  unfold Finish
  rw [resume]
  unfold k_threshold
  repeat' split
  counter_close

theorem k_later_ok (a : Point τ) (out : Payload τ .key) :
    Finish (τ:=τ) (.later a) out := by
  unfold Finish
  rw [resume]
  unfold k_later
  counter_close

theorem k_filter_ok (k : Point τ) (out : Payload τ .maybe) :
    Finish (τ:=τ) (.filter k) out := by
  unfold Finish
  rw [resume]
  unfold k_filter
  counter_close

theorem k_last_ok (out : Payload τ .tag) :
    Finish (τ:=τ) (.last) out := by
  unfold Finish
  rw [resume]
  unfold k_last
  counter_close

theorem k_probeFirst_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.probeFirst h u v a b) out := by
  unfold Finish
  rw [resume]
  unfold k_probeFirst
  counter_close

theorem k_probeSecond_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.probeSecond h u v a b i) out := by
  unfold Finish
  rw [resume]
  unfold k_probeSecond
  counter_close

theorem k_probeHit_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .maybe) :
    Finish (τ:=τ) (.probeHit h v x y) out := by
  unfold Finish
  rw [resume]
  unfold k_probeHit
  repeat' split
  counter_close

theorem k_probeValue_ok (out : Payload τ .value) :
    Finish (τ:=τ) (.probeValue) out := by
  unfold Finish
  rw [resume]
  unfold k_probeValue
  counter_close

theorem k_probeL_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.probeL h v x y) out := by
  unfold Finish
  rw [resume]
  unfold k_probeL
  counter_close

theorem k_probeR_ok (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.probeR h v x y i) out := by
  unfold Finish
  rw [resume]
  unfold k_probeR
  counter_close

theorem k_both_ok (h : Heap τ) (u : Window τ) (c : Nat) (out : Payload τ .key) :
    Finish (τ:=τ) (.both h u c) out := by
  unfold Finish
  rw [resume]
  unfold k_both
  counter_close

theorem k_joinL_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.joinL h u v a b) out := by
  unfold Finish
  rw [resume]
  unfold k_joinL
  counter_close

theorem k_joinR_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.joinR h u v a b l) out := by
  unfold Finish
  rw [resume]
  unfold k_joinR
  repeat' split
  counter_close

theorem k_joinX_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.joinX h u v a b l r) out := by
  unfold Finish
  rw [resume]
  unfold k_joinX
  counter_close

theorem k_joinY_ok (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (out : Payload τ .value) :
    Finish (τ:=τ) (.joinY h u v a b l r p) out := by
  unfold Finish
  rw [resume]
  unfold k_joinY
  try dsimp only
  repeat' split
  counter_close

theorem k_joinHit_ok (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (out : Payload τ .maybe) :
    Finish (τ:=τ) (.joinHit h u v c s t) out := by
  unfold Finish
  rw [resume]
  unfold k_joinHit
  repeat' split
  counter_close

theorem k_splitOn_ok (out : Payload τ .key) :
    Finish (τ:=τ) (.splitOn) out := by
  unfold Finish
  rw [resume]
  unfold k_splitOn
  counter_close

theorem k_changeL_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (out : Payload τ .tag) :
    Finish (τ:=τ) (.changeL h u v old y a b) out := by
  unfold Finish
  rw [resume]
  unfold k_changeL
  counter_close

theorem k_changeR_ok (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .tag) :
    Finish (τ:=τ) (.changeR h u v old y a b l) out := by
  unfold Finish
  rw [resume]
  unfold k_changeR
  try dsimp only
  repeat' split
  counter_close

end Counter
end Registers
end Engine
end Interval.Live
