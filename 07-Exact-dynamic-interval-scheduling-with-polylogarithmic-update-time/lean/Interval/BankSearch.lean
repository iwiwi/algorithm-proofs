module

public import Interval.BankAVL

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

theorem op_point_safe (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.point h x n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_point
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_inverse_safe (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Entry (τ:=τ) (.inverse h k z n p a) := by
  intro σ ok
  rw [dispatch]
  unfold op_inverse
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_suffix_safe (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Entry (τ:=τ) (.suffix h x n p a) := by
  intro σ ok
  rw [dispatch]
  unfold op_suffix
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_prefixPart_safe (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Entry (τ:=τ) (.prefixPart h x n p a) := by
  intro σ ok
  rw [dispatch]
  unfold op_prefixPart
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_span_safe (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.span h x y n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_span
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok | exact And.intro ok ok

theorem op_locate_safe (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Entry (τ:=τ) (.locate h x n p) := by
  intro σ ok
  rw [dispatch]
  unfold op_locate
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_earlier_safe (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Entry (τ:=τ) (.earlier h y n p a) := by
  intro σ ok
  rw [dispatch]
  unfold op_earlier
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact ok

theorem op_tall_safe (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Entry (τ:=τ) (.tall h p q) := by
  intro σ ok
  rw [dispatch]
  unfold op_tall
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem op_observe_safe (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Entry (τ:=τ) (.observe h t s x) := by
  intro σ ok
  rw [dispatch]
  unfold op_observe
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem op_seek_safe (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Entry (τ:=τ) (.seek h u k z) := by
  intro σ ok
  rw [dispatch]
  unfold op_seek
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact ok | exact And.intro ok ok

theorem op_ask_safe (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Entry (τ:=τ) (.ask h u a b i j) := by
  intro σ ok
  rw [dispatch]
  unfold op_ask
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem op_probe_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Entry (τ:=τ) (.probe h u v a b) := by
  intro σ ok
  rw [dispatch]
  unfold op_probe
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem op_both_safe (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Entry (τ:=τ) (.both h u v c k z) := by
  intro σ ok
  rw [dispatch]
  unfold op_both
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem op_joinTest_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Entry (τ:=τ) (.joinTest h u v a b) := by
  intro σ ok
  rw [dispatch]
  unfold op_joinTest
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem op_changeTest_safe (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Entry (τ:=τ) (.changeTest h u v old y a b) := by
  intro σ ok
  rw [dispatch]
  unfold op_changeTest
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_suffix_safe (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Return (τ:=τ) (.suffix h y n p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_suffix
  change Sees σ h at ok
  apply same
  exact And.intro ok True.intro

theorem k_pick_safe (v : Tag τ) :
    Return (τ:=τ) (.pick v) := by
  intro σ out ok seen
  rw [resume]
  unfold k_pick
  apply same
  exact True.intro

theorem k_firstHit_safe (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Return (τ:=τ) (.firstHit h p q) := by
  intro σ out ok seen
  rw [resume]
  unfold k_firstHit
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem k_isSome_safe  :
    Return (τ:=τ) (.isSome) := by
  intro σ out ok seen
  rw [resume]
  unfold k_isSome
  apply same
  exact True.intro

theorem k_atPoint_safe (h : Heap τ) (s : Ptr τ) (x : Point τ) :
    Return (τ:=τ) (.atPoint h s x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_atPoint
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem k_atJob_safe (x : Point τ) :
    Return (τ:=τ) (.atJob x) := by
  intro σ out ok seen
  rw [resume]
  unfold k_atJob
  apply same
  repeat' split
  all_goals exact True.intro

theorem k_threshold_safe (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) :
    Return (τ:=τ) (.threshold h s k z) := by
  intro σ out ok seen
  rw [resume]
  unfold k_threshold
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem k_later_safe (a : Point τ) :
    Return (τ:=τ) (.later a) := by
  intro σ out ok seen
  rw [resume]
  unfold k_later
  apply same
  exact True.intro

theorem k_filter_safe (k : Point τ) :
    Return (τ:=τ) (.filter k) := by
  intro σ out ok seen
  rw [resume]
  unfold k_filter
  apply same
  exact True.intro

theorem k_last_safe  :
    Return (τ:=τ) (.last) := by
  intro σ out ok seen
  rw [resume]
  unfold k_last
  apply same
  exact True.intro

theorem k_probeFirst_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Return (τ:=τ) (.probeFirst h u v a b) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeFirst
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_probeSecond_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) :
    Return (τ:=τ) (.probeSecond h u v a b i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeSecond
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_probeHit_safe (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) :
    Return (τ:=τ) (.probeHit h v x y) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeHit
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact And.intro ok True.intro | exact And.intro ok ok

theorem k_probeValue_safe  :
    Return (τ:=τ) (.probeValue) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeValue
  apply same
  exact True.intro

theorem k_probeL_safe (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) :
    Return (τ:=τ) (.probeL h v x y) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeL
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_probeR_safe (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) :
    Return (τ:=τ) (.probeR h v x y i) := by
  intro σ out ok seen
  rw [resume]
  unfold k_probeR
  change Sees σ h at ok
  apply same
  exact ok

theorem k_both_safe (h : Heap τ) (u : Window τ) (c : Nat) :
    Return (τ:=τ) (.both h u c) := by
  intro σ out ok seen
  rw [resume]
  unfold k_both
  change Sees σ h at ok
  apply same
  exact ok

theorem k_joinL_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Return (τ:=τ) (.joinL h u v a b) := by
  intro σ out ok seen
  rw [resume]
  unfold k_joinL
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_joinR_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) :
    Return (τ:=τ) (.joinR h u v a b l) := by
  intro σ out ok seen
  rw [resume]
  unfold k_joinR
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact And.intro ok True.intro | exact And.intro ok ok

theorem k_joinX_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) :
    Return (τ:=τ) (.joinX h u v a b l r) := by
  intro σ out ok seen
  rw [resume]
  unfold k_joinX
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_joinY_safe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) :
    Return (τ:=τ) (.joinY h u v a b l r p) := by
  intro σ out ok seen
  rw [resume]
  unfold k_joinY
  dsimp only
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact And.intro ok True.intro | exact True.intro | exact And.intro ok ok

theorem k_joinHit_safe (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) :
    Return (τ:=τ) (.joinHit h u v c s t) := by
  intro σ out ok seen
  rw [resume]
  unfold k_joinHit
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro

theorem k_splitOn_safe  :
    Return (τ:=τ) (.splitOn) := by
  intro σ out ok seen
  rw [resume]
  unfold k_splitOn
  apply same
  exact True.intro

theorem k_changeL_safe (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Return (τ:=τ) (.changeL h u v old y a b) := by
  intro σ out ok seen
  rw [resume]
  unfold k_changeL
  change Sees σ h at ok
  apply same
  exact And.intro ok ok

theorem k_changeR_safe (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) :
    Return (τ:=τ) (.changeR h u v old y a b l) := by
  intro σ out ok seen
  rw [resume]
  unfold k_changeR
  dsimp only
  change Sees σ h at ok
  apply same
  repeat' split
  all_goals first | exact True.intro | exact And.intro ok True.intro | exact ok

end Storage
end Engine
end Interval.Live
