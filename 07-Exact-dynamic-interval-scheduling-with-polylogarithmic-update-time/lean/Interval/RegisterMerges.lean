module

public import Interval.RegisterTreeOps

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

macro "regnum" : tactic =>
  `(tactic| (
    simp (config := {failIfUnchanged := false}) only [command,request,frame,result,
      stamp,returnStack,returnParent,finishWith,Value.add,List.length_cons,List.length_nil]
    <;> omega
  ))

variable {σ : Scale} {δ : Nat}

theorem op_merge_fits (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Start σ δ (τ:=τ) (.merge h k p q) := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p ∧ Pointer (2*σ.cap) (δ+1) q := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_merge
  exact ⟨⟨memH.length,Hq,Nat.zero_le _⟩,Hk,Hp,Hq⟩

theorem op_dye_fits (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Start σ δ (τ:=τ) (.dye h right p v) := by
  intro ctx
  obtain ⟨Hp,Hv⟩ : PairFit (2*σ.cap) (δ+1) p ∧ Val (2*σ.cap) (δ+1) v := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_dye
  exact ⟨⟨memH.length,Hp.full⟩,Hp,Hv⟩

theorem op_spread_fits (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Start σ δ (τ:=τ) (.spread h k p q v) := by
  intro ctx
  obtain ⟨Hk,Hp,Hq,Hv⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q ∧ Val (2*σ.cap) (δ+1) v := ctx.args
  rw [dispatch]
  unfold op_spread
  exact ⟨⟨Hp,Hv⟩,Hk,Hq,Hv⟩

theorem op_mask_fits (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Start σ δ (τ:=τ) (.mask h k p q) := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_mask
  exact ⟨⟨memH.length,Hq.full,Nat.zero_le _⟩,Hk,Hp,Hq⟩

theorem op_fuse_fits (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Start σ δ (τ:=τ) (.fuse h k p q) := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ PairFit (2*σ.cap) (δ+1) p ∧ PairFit (2*σ.cap) (δ+1) q := ctx.args
  rw [dispatch]
  unfold op_fuse
  exact ⟨⟨Hk,Hp.full,Hq.full⟩,Hk,Hp,Hq⟩

theorem op_slice_fits (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Start σ δ (τ:=τ) (.slice h right k s) := by
  intro ctx
  obtain ⟨Hk,Hs⟩ : Pos (δ+1) k ∧ SourceFit (2*σ.cap) (δ+1) s := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_slice
  exact ⟨⟨Hk,memH.length,Hs.old.full⟩,Hk,Hs.old.mask,Hs.base⟩

theorem op_assemble_fits (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Start σ δ (τ:=τ) (.assemble h m s) := by
  intro ctx
  obtain ⟨Hm,Hs⟩ : PlanFit (2*σ.cap) (δ+1) m ∧ SourceFit (2*σ.cap) (δ+1) s := ctx.args
  rw [dispatch]
  unfold op_assemble
  cases m with
  | page => exact ⟨taking Hs Hm,lit _⟩
  | node x l r =>
    obtain ⟨K,L,R⟩ := Hm
    exact ⟨⟨K,Hs⟩,K,L,R,Hs⟩

theorem k_boundary_fits (k : Point τ) (out : Payload τ .border) :
    Finish σ δ (τ:=τ) (.boundary k) out := by
  intro ctx
  have Hk : Pos (δ+1) k := ctx.args
  have rep : May (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  have words : out.2 + (0) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_boundary
  refine ⟨?_,by regnum⟩
  have p := rep.1
  cases e : out.1 with
  | none => exact Hk
  | some x => rw [e] at p; exact p

theorem k_balanceL_fits (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.balanceL k p) out := by
  intro ctx
  obtain ⟨Hk,Hp⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_balanceL
  exact ⟨memV.balance _ k p out.value,by regnum⟩

theorem k_balanceR_fits (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.balanceR k p) out := by
  intro ctx
  obtain ⟨Hk,Hp⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_balanceR
  exact ⟨memV.balance _ k out.value p,by regnum⟩

theorem k_increase_fits (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.increase n) out := by
  intro ctx
  have Hn : n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_increase
  exact ⟨rep.1,by regnum⟩

theorem k_clipJoin_fits (right : Bool) (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.clipJoin right k p) out := by
  intro ctx
  obtain ⟨Hk,Hp⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_clipJoin
  dsimp only
  split
  · exact ⟨⟨Hk,memV.join _ _,rep.1,Hp⟩,by regnum⟩
  · exact ⟨⟨Hk,memV.join _ _,Hp,rep.1⟩,by regnum⟩

theorem k_seam_fits (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .first) :
    Finish σ δ (τ:=τ) (.seam h k p q) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hq⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p ∧ Pointer (2*σ.cap) (δ+1) q := ctx.args
  have rep : Label (2*σ.cap) (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  have words : out.2 + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_seam
  split
  · exact ⟨⟨memH.length,Hq⟩,Hp,Hq,rep.2⟩
  · exact ⟨⟨Hk,memH.join _ _,Hp,Hq⟩,by regnum⟩

theorem k_cross_fits (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (out : Payload τ .border) :
    Finish σ δ (τ:=τ) (.cross h p q n) out := by
  intro ctx
  obtain ⟨Hp,Hq,Hn⟩ : Pointer (2*σ.cap) (δ+1) p ∧ Pointer (2*σ.cap) (δ+1) q ∧ n ≤ σ.cap := ctx.args
  have rep : May (δ+1) out.1 ∧ out.2 ≤ σ.cap := ctx.reply
  have words : out.2 + (n) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_cross
  have len : 1+n+out.2 ≤ σ.cap := by regnum
  have pfit := rep.1
  split
  · exact ⟨Hp,len⟩
  · rename_i x e
    rw [e] at pfit
    exact ⟨⟨pfit,memH.length,Hq⟩,pfit,Hp,len⟩

theorem k_trimmed_fits (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Finish σ δ (τ:=τ) (.trimmed k p n) out := by
  intro ctx
  obtain ⟨Hk,Hp,Hn⟩ : Pos (δ+1) k ∧ Pointer (2*σ.cap) (δ+1) p ∧ n ≤ σ.cap := ctx.args
  have rep : Pointer (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (n) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_trimmed
  exact ⟨⟨Hk,memV.join _ _,Hp,rep.1⟩,by regnum⟩

end Registers
end Engine
end Interval.Live
