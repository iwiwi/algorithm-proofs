module

public import Interval.RegisterMerges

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

theorem k_fill_fits (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (out : Payload τ .border) :
    Finish σ δ (τ:=τ) (.fill h right p v) out := by
  intro ctx
  obtain ⟨Hp,Hv⟩ : PairFit (2*σ.cap) (δ+1) p ∧ Val (2*σ.cap) (δ+1) v := ctx.args
  have rep : May (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  have words : out.2 + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_fill
  have hit := rep.1
  split
  · exact ⟨Hv,by regnum⟩
  · rename_i x e
    rw [e] at hit
    exact ⟨⟨hit,memH.length,Hp.mask⟩,hit,Hv,rep.2⟩

theorem k_dyed_fits (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.dyed right k v n) out := by
  intro ctx
  obtain ⟨Hk,Hv,Hn⟩ : Pos (δ+1) k ∧ Val (2*σ.cap) (δ+1) v ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_dyed
  dsimp only
  split
  · exact ⟨⟨Hk,Hv,rep.1⟩,by regnum⟩
  · exact ⟨⟨Hk,rep.1,Hv⟩,by regnum⟩

theorem k_coat_fits (k : Point τ) (q : Two τ) (v : Value τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.coat k q v) out := by
  intro ctx
  obtain ⟨Hk,Hq,Hv⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) q ∧ Val (2*σ.cap) (δ+1) v := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_coat
  exact ⟨⟨Hq,Hv⟩,Hk,rep.1,rep.2⟩

theorem k_coated_fits (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.coated k p n) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hn⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_coated
  exact ⟨⟨Hk,Hp,rep.1⟩,by regnum⟩

theorem k_sampleMask_fits (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .first) :
    Finish σ δ (τ:=τ) (.sampleMask h k p q) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q := ctx.args
  have rep : Label (2*σ.cap) (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_sampleMask
  exact ⟨⟨memH.length,Hq.mask,Nat.zero_le _⟩,Hk,Hp,Hq,rep.1,rep.2⟩

theorem k_selected_fits (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (out : Payload τ .first) :
    Finish σ δ (τ:=τ) (.selected h k p q a n) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hq,Ha,Hn⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q ∧ Label (2*σ.cap) (δ+1) a ∧ n ≤ σ.cap := ctx.args
  have rep : Label (2*σ.cap) (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  have lo := ctx.low
  have words : out.2 + (n) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_selected
  have col := Label.pick (memH.edge lo (wide _) Hp.mask).1 rep.1
  dsimp only
  by_cases sel : sameTag (Phys.edge h p.full) a = true
  · rw [ite_eq_left sel]
    generalize Rope.pick (Phys.edge h p.mask) out.1 = c at col ⊢
    cases c with
    | none => exact ⟨⟨Hk,Hp.mask,Hq.mask⟩,by regnum⟩
    | some => exact ⟨⟨Hk,Hp,Hq,col⟩,by regnum⟩
  · rw [ite_eq_right sel]
    exact ⟨⟨Hk,Hp.mask,Hq.mask⟩,by regnum⟩

theorem k_fuseFull_fits (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.fuseFull k p q) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_fuseFull
  exact ⟨⟨Hk,Hp,Hq⟩,rep.1,rep.2⟩

theorem k_fuseMask_fits (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.fuseMask full n) out := by
  intro ctx
  obtain ⟨Hfull,Hn⟩ : Pointer (2*σ.cap) (δ+1) full ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_fuseMask
  exact ⟨⟨rep.1,Hfull⟩,by regnum⟩

theorem k_sliceFull_fits (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.sliceFull right k mask base) out := by
  intro ctx
  obtain ⟨Hk,Hmask,Hbase⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) mask ∧ Pointer (2*σ.cap) (δ+1) base := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_sliceFull
  exact ⟨⟨Hk,memV.length,Hmask⟩,Hk,rep.1,Hbase,rep.2⟩

theorem k_sliceMask_fits (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.sliceMask right k full base n) out := by
  intro ctx
  obtain ⟨Hk,Hfull,Hbase,Hn⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) full ∧ Pointer (2*σ.cap) (δ+1) base ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_sliceMask
  exact ⟨⟨Hk,memV.length,Hbase⟩,rep.1,Hfull,by regnum⟩

theorem k_sliceBase_fits (mask : Ptr τ) (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.sliceBase mask full n) out := by
  intro ctx
  obtain ⟨Hmask,Hfull,Hn⟩ : Pointer (2*σ.cap) (δ+1) mask ∧ Pointer (2*σ.cap) (δ+1) full ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_sliceBase
  exact ⟨⟨⟨Hmask,Hfull⟩,rep.1⟩,by regnum⟩

theorem k_halfL_fits (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (out : Payload τ .source) :
    Finish σ δ (τ:=τ) (.halfL k l r s) out := by
  intro ctx
  obtain ⟨Hk,Hl,Hr,Hs⟩ : Pos (δ+1) k ∧ PlanFit (2*σ.cap) (δ+1) l ∧ PlanFit (2*σ.cap) (δ+1) r ∧ SourceFit (2*σ.cap) (δ+1) s := ctx.args
  have rep : SourceFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_halfL
  exact ⟨⟨Hk,Hs⟩,Hk,Hl,Hr,rep.1,rep.2⟩

theorem k_halfR_fits (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (out : Payload τ .source) :
    Finish σ δ (τ:=τ) (.halfR k l r left n) out := by
  intro ctx
  obtain ⟨Hk,Hl,Hr,Hleft,Hn⟩ : Pos (δ+1) k ∧ PlanFit (2*σ.cap) (δ+1) l ∧ PlanFit (2*σ.cap) (δ+1) r ∧ SourceFit (2*σ.cap) (δ+1) left ∧ n ≤ σ.cap := ctx.args
  have rep : SourceFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_halfR
  exact ⟨⟨Hl,Hleft⟩,Hk,Hr,rep.1,by regnum⟩

theorem k_assembledL_fits (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (out : Payload τ .panel) :
    Finish σ δ (τ:=τ) (.assembledL k r other n) out := by
  intro ctx
  obtain ⟨Hk,Hr,Hother,Hn⟩ : Pos (δ+1) k ∧ PlanFit (2*σ.cap) (δ+1) r ∧ SourceFit (2*σ.cap) (δ+1) other ∧ n ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_assembledL
  exact ⟨⟨Hr,Hother⟩,Hk,rep.1,by regnum⟩

theorem k_assembledR_fits (k : Point τ) (left : Two τ) (n : Nat) (out : Payload τ .panel) :
    Finish σ δ (τ:=τ) (.assembledR k left n) out := by
  intro ctx
  obtain ⟨Hk,Hleft,Hn⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) left ∧ n ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_assembledR
  exact ⟨⟨Hk,Hleft,rep.1⟩,by regnum⟩

theorem k_united_fits (n : Nat) (out : Payload τ .panel) :
    Finish σ δ (τ:=τ) (.united n) out := by
  intro ctx
  have Hn : n ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_united
  exact ⟨rep.1,by regnum⟩

end Registers
end Engine
end Interval.Live
