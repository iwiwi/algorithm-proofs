module

public import Interval.RegisterObserve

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

theorem k_probeFirst_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.probeFirst h u v a b) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeFirst
  exact ⟨⟨Hu.table.full,Hu.starts,Hb⟩,Hu,Hv,Ha,Hb,rep⟩

theorem k_probeSecond_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.probeSecond h u v a b i) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb,Hi⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) i := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeSecond
  exact ⟨⟨Hu,Ha,Hb,Hi,rep⟩,Hv,Hi.last,rep.last⟩

theorem k_probeHit_fits (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.probeHit h v x y) out := by
  intro ctx
  obtain ⟨Hv,Hx,Hy⟩ : WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) x ∧ Pos (δ+1) y := ctx.args
  have rep : May (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeHit
  cases out with
  | none => exact ⟨⟨Hv.table.full,Hv.starts,Hx⟩,Hv,Hx,Hy⟩
  | some => exact ⟨⟨Hv.table.full,Hv.starts,rep⟩,trivial⟩

theorem k_probeValue_fits (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.probeValue) out := by
  intro ctx
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeValue
  exact rep.last

theorem k_probeL_fits (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.probeL h v x y) out := by
  intro ctx
  obtain ⟨Hv,Hx,Hy⟩ : WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) x ∧ Pos (δ+1) y := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeL
  exact ⟨⟨Hv.table.full,Hv.starts,Hy⟩,Hv,Hx,Hy,rep⟩

theorem k_probeR_fits (h : Heap τ) (v : Window τ) (x : Point τ) (y : Point τ) (i : Value τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.probeR h v x y i) out := by
  intro ctx
  obtain ⟨Hv,Hx,Hy,Hi⟩ : WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) x ∧ Pos (δ+1) y ∧ Val σ.cap (δ+1) i := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_probeR
  exact ⟨Hv,Hx,Hy,Hi,rep⟩

theorem k_both_fits (h : Heap τ) (u : Window τ) (c : Nat) (out : Payload τ .key) :
    Finish σ δ (τ:=τ) (.both h u c) out := by
  intro ctx
  obtain ⟨Hu,Hc⟩ : WindowFit σ.cap (δ+1) u ∧ c ≤ σ.cap := ctx.args
  have rep : Pos (δ+1) out := ctx.reply
  rw [resume]
  unfold k_both
  exact ⟨Hu,same _ Hc,rep⟩

theorem k_joinL_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.joinL h u v a b) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_joinL
  exact ⟨⟨Hu.table.full,Hu.starts,Hb⟩,Hu,Hv,Ha,Hb,rep⟩

theorem k_joinR_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.joinR h u v a b l) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb,Hl⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) l := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_joinR
  split
  · exact ⟨⟨Hu,same _ rep.count,trivial⟩,trivial⟩
  · exact ⟨⟨Hv.table.full,Hv.starts,Hl.last⟩,Hu,Hv,Ha,Hb,Hl,rep⟩

theorem k_joinX_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.joinX h u v a b l r) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb,Hl,Hr⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) l ∧ Val σ.cap (δ+1) r := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_joinX
  exact ⟨⟨Hv.table.full,Hv.starts,Hr.last⟩,Hu,Hv,Ha,Hb,Hl,Hr,rep⟩

theorem k_joinY_fits (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) (l : Value τ) (r : Value τ) (p : Value τ) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.joinY h u v a b l r p) out := by
  intro ctx
  obtain ⟨Hu,Hv,Ha,Hb,Hl,Hr,Hp⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) l ∧ Val σ.cap (δ+1) r ∧ Val σ.cap (δ+1) p := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_joinY
  have pfit := Hp.plus Hl
  have qfit := rep.plus Hr
  dsimp only
  split
  · exact ⟨⟨Hu,Hv,Hl.count,qfit.count,trivial⟩,trivial⟩
  · split
    · trivial
    · exact ⟨⟨Hu,Hv,Ha,Hb⟩,Hu,Hv,Hl.count,pfit,qfit⟩

theorem k_joinHit_fits (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (s : Value τ) (t : Value τ) (out : Payload τ .maybe) :
    Finish σ δ (τ:=τ) (.joinHit h u v c s t) out := by
  intro ctx
  obtain ⟨Hu,Hv,Hc,Hs,Ht⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ c ≤ σ.cap ∧ Val (2*σ.cap) (δ+1) s ∧ Val (2*σ.cap) (δ+1) t := ctx.args
  have rep : May (δ+1) out := ctx.reply
  rw [resume]
  unfold k_joinHit
  cases out with
  | none => trivial
  | some y =>
    have small : Pos δ y := ctx.prevValue
    dsimp only
    split
    · exact Hs
    · exact ⟨⟨Hu,Hv,Hc,Hs.count,cross s small⟩,trivial⟩

theorem k_splitOn_fits (out : Payload τ .key) :
    Finish σ δ (τ:=τ) (.splitOn) out := by
  intro ctx
  have rep : Pos (δ+1) out := ctx.reply
  rw [resume]
  unfold k_splitOn
  exact rep

theorem k_changeL_fits (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.changeL h u v old y a b) out := by
  intro ctx
  obtain ⟨Hu,Hv,Hold,Hy,Ha,Hb⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pointer σ.cap (δ+1) old ∧ Pos (δ+1) y ∧ Pos (δ+1) a ∧ Pos (δ+1) b := ctx.args
  have rep : Label σ.cap (δ+1) out := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_changeL
  exact ⟨⟨Hb,memH.enough,Hold⟩,Hu,Hv,Hold,Hy,Ha,Hb,Label.get rep Ha⟩

theorem k_changeR_fits (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) (l : Value τ) (out : Payload τ .tag) :
    Finish σ δ (τ:=τ) (.changeR h u v old y a b l) out := by
  intro ctx
  obtain ⟨Hu,Hv,Hold,Hy,Ha,Hb,Hl⟩ : WindowFit σ.cap (δ+1) u ∧ WindowFit σ.cap (δ+1) v ∧ Pointer σ.cap (δ+1) old ∧ Pos (δ+1) y ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ Val σ.cap (δ+1) l := ctx.args
  have rep : Label σ.cap (δ+1) out := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_changeR
  have R := Label.get rep Hb
  have low : Pos δ y := ctx.prevArgs.2.2.2.1
  dsimp only
  split
  · trivial
  · split
    · exact ⟨⟨same _ (lit σ),trivial,memH.enough,Hold,trivial⟩,trivial⟩
    · split
      · exact ⟨⟨same _ R.count,trivial,memH.enough,Hold,trivial⟩,trivial⟩
      · split
        · split
          · exact ⟨Hu,Hv,Ha,Hb⟩
          · exact ⟨⟨same _ Hl.count,cross l low,memH.enough,Hold,trivial⟩,trivial⟩
        · trivial

end Registers
end Engine
end Interval.Live
