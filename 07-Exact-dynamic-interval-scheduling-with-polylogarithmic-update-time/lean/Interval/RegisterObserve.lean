module

public import Interval.RegisterSearch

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

variable {σ : Scale} {δ : Nat}

theorem op_tall_fits (h : Heap τ) (p : Ptr τ) (q : Ptr τ) :
    Start σ δ (τ:=τ) (.tall h p q) := by
  intro ctx
  obtain ⟨Hp,Hq⟩ : Pointer σ.cap (δ+1) p ∧ Pointer σ.cap (δ+1) q := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_tall
  unfold locatePair
  split
  · exact ⟨⟨trivial,memH.enough,Hp⟩,Hp,Hq⟩
  · exact ⟨⟨trivial,memH.enough,Hq⟩,Hp,Hq⟩

theorem op_observe_fits (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) :
    Start σ δ (τ:=τ) (.observe h t s x) := by
  intro ctx
  obtain ⟨Ht,Hs,Hx⟩ : Pointer σ.cap (δ+1) t ∧ Pointer σ.cap (δ+1) s ∧ Pos (δ+1) x := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_observe
  exact ⟨⟨Hx,memH.enough,Ht⟩,Hs,Hx⟩

theorem op_seek_fits (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) :
    Start σ δ (τ:=τ) (.seek h u k z) := by
  intro ctx
  obtain ⟨Hu,Hk,Hz⟩ : WindowFit σ.cap (δ+1) u ∧ k ≤ 2*σ.cap ∧ Pos (δ+1) z := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_seek
  split
  · exact ⟨Hk,Hz,memH.enough,Hu.table.full,trivial⟩
  · exact ⟨⟨same _ (lit σ),trivial,memH.enough,Hu.table.full,trivial⟩,Hu.starts,Hk,Hz⟩

theorem op_ask_fits (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) :
    Start σ δ (τ:=τ) (.ask h u a b i j) := by
  intro ctx
  obtain ⟨Hu,Ha,Hb,Hi,Hj⟩ : WindowFit σ.cap (δ+1) u ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) i ∧ Val σ.cap (δ+1) j := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_ask
  split
  · trivial
  · split
    · exact ⟨⟨Hi.last,memH.enough,Hu.ends⟩,Hj.last⟩
    · exact ⟨⟨Ha,Hb,memH.enough,Hu.table.mask⟩,trivial⟩

theorem op_probe_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Start σ δ (τ:=τ) (.probe h u v a b) := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  rw [dispatch]
  unfold op_probe
  exact ⟨⟨Hu.table.full,Hu.starts,Ha⟩,Hu,Hv,Ha,Hb⟩

theorem op_both_fits (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) :
    Start σ δ (τ:=τ) (.both h u v c k z) := by
  intro ctx
  obtain ⟨Hu,Hv,Hc,Hk,Hz⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ c ≤ σ.cap ∧ k ≤ 2*σ.cap ∧ Pos (δ+1) z := ctx.args
  rw [dispatch]
  unfold op_both
  exact ⟨⟨Hv,Nat.le_trans (Nat.sub_le _ _) Hk,Hz⟩,Hu,Hc⟩

theorem op_joinTest_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) :
    Start σ δ (τ:=τ) (.joinTest h u v a b) := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  rw [dispatch]
  unfold op_joinTest
  exact ⟨⟨Hu.table.full,Hu.starts,Ha⟩,Hu,Hv,Ha,Hb⟩

theorem op_changeTest_fits (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) :
    Start σ δ (τ:=τ) (.changeTest h u v old y a b) := by
  intro ctx
  obtain ⟨Hu,Hv,Hold,Hy,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pointer σ.cap (δ+1) old ∧ Pos (δ+1) y ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_changeTest
  exact ⟨⟨Ha,memH.enough,Hold⟩,Hu,Hv,Hold,Hy,Ha,Hb⟩

theorem k_suffix_fits (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.suffix h y n p) out := by
  intro ctx
  obtain ⟨Hy,Hn,Hp⟩ : Pos (δ+1) y ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : Label σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_suffix
  exact ⟨⟨Hy,Hn,Hp,trivial⟩,rep⟩

theorem k_pick_fits (v : Tag τ) (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.pick v) out := by
  intro ctx
  have Hv : Label σ.cap (δ+1) v := ctx.args
  have rep : Label σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_pick
  exact Label.pick Hv rep

theorem k_firstHit_fits (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.firstHit h p q) out := by
  intro ctx
  obtain ⟨Hp,Hq⟩ : Pointer σ.cap (δ+1) p ∧ Pointer σ.cap (δ+1) q := ctx.args
  have rep : May (δ+1) out := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_firstHit
  cases out with
  | none => trivial
  | some x =>
    dsimp only
    unfold locatePair
    split
    · exact ⟨⟨rep,memH.enough,Hp⟩,trivial⟩
    · exact ⟨⟨rep,memH.enough,Hq⟩,trivial⟩

theorem k_isSome_fits (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.isSome) out := by
  intro ctx
  have rep : May (δ+1) out := ctx.reply
  rw [resume]
  unfold k_isSome
  trivial

theorem k_atPoint_fits (h : Heap τ) (s : Ptr τ) (x : Point τ) (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.atPoint h s x) out := by
  intro ctx
  obtain ⟨Hs,Hx⟩ : Pointer σ.cap (δ+1) s ∧ Pos (δ+1) x := ctx.args
  have rep : Label σ.cap (δ+1) out := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_atPoint
  cases out with
  | none => exact ⟨⟨Hx,memH.enough,Hs⟩,Hx⟩
  | some => exact rep

theorem k_atJob_fits (x : Point τ) (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.atJob x) out := by
  intro ctx
  have Hx : Pos (δ+1) x := ctx.args
  have rep : May (δ+1) out := ctx.reply
  rw [resume]
  unfold k_atJob
  cases out with
  | none => exact ⟨Nat.zero_le _,Hx⟩
  | some => exact ⟨lit _,rep⟩

theorem k_threshold_fits (h : Heap τ) (s : Ptr τ) (k : Nat) (z : Point τ) (out : Payload τ .key) :
    Finish σ δ (τ:=τ) (.threshold h s k z) out := by
  intro ctx
  obtain ⟨Hs,Hk,Hz⟩ : Pointer σ.cap (δ+1) s ∧ k ≤ 2*σ.cap ∧ Pos (δ+1) z := ctx.args
  have rep : Pos (δ+1) out := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_threshold
  split
  · exact later_fit rep (later_fit (memH.fence lo Hs) Hz)
  · exact ⟨⟨Hz,memH.enough,Hs,trivial⟩,rep⟩

theorem k_later_fits (a : Point τ) (out : Payload τ .key) :
    Finish σ δ (τ:=τ) (.later a) out := by
  intro ctx
  have Ha : Pos (δ+1) a := ctx.args
  have rep : Pos (δ+1) out := ctx.reply
  rw [resume]
  unfold k_later
  exact later_fit Ha rep

theorem k_filter_fits (k : Point τ) (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.filter k) out := by
  intro ctx
  have Hk : Pos (δ+1) k := ctx.args
  have rep : May (δ+1) out := ctx.reply
  rw [resume]
  unfold k_filter
  cases out with
  | none => trivial
  | some y =>
    simp only [Option.filter]
    split
    · exact rep
    · trivial

theorem k_last_fits (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.last) out := by
  intro ctx
  have rep : Label σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_last
  cases out with
  | none => trivial
  | some v => exact (show Val σ.cap (δ+1) v from rep).last

end Registers
end Engine
end Interval.Live
