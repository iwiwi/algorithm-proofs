module

public import Interval.RegisterRule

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

theorem op_first_fits (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Start σ δ (τ:=τ) (.first h n p a) := by
  intro ctx
  obtain ⟨Hn,Hp,Ha⟩ : n ≤ σ.cap ∧ Pointer (2*σ.cap) (δ+1) p ∧ a ≤ σ.cap := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_first
  have extra : a+1 ≤ σ.cap := Nat.le_of_succ_le ctx.words
  cases n with
  | zero => exact ⟨(memH.edge lo (wide _) Hp).1,extra⟩
  | succ n =>
    have b := memH.branch lo (wide _) Hp
    dsimp only
    generalize Phys.peek h p = z at b ⊢
    cases z with
    | run => exact ⟨b,extra⟩
    | node _ _ _ _ _ _ =>
      obtain ⟨_,_,_,_,l,_⟩ := b
      exact ⟨Nat.le_of_succ_le Hn,l,extra⟩

theorem op_border_fits (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.border h right n p) := by
  intro ctx
  obtain ⟨Hn,Hp⟩ : n ≤ σ.cap ∧ Pointer (2*σ.cap) (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_border
  cases n with
  | zero => exact ⟨trivial,lit _⟩
  | succ n =>
    have b := memH.branch lo (wide _) Hp
    dsimp only
    generalize Phys.peek h p = z at b ⊢
    cases z with
    | run => exact ⟨trivial,lit _⟩
    | node _ _ _ _ l r =>
      obtain ⟨_,_,_,key,L,R⟩ := b
      dsimp only
      split
      · exact ⟨⟨Nat.le_of_succ_le Hn,R⟩,key⟩
      · exact ⟨⟨Nat.le_of_succ_le Hn,L⟩,key⟩

theorem op_meld_fits (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Start σ δ (τ:=τ) (.meld h k n p q) := by
  intro ctx
  obtain ⟨Hk,Hn,Hp,Hq⟩ : Pos (δ+1) k ∧ n ≤ σ.cap ∧ Pointer (2*σ.cap) (δ+1) p ∧ Pointer (2*σ.cap) (δ+1) q := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_meld
  have one : command σ (δ+1) (.ret (a:=.rope) (stamp (Phys.fork h k p q) 1)) :=
    ⟨memH.fork _ k p q,lit _⟩
  cases n with
  | zero => exact one
  | succ n =>
    dsimp only
    split
    · have b := memH.branch lo (wide _) Hp
      generalize Phys.peek h p = z at b ⊢
      cases z with
      | run => exact one
      | node _ _ _ _ _ _ =>
        obtain ⟨_,_,_,key,L,R⟩ := b
        exact ⟨⟨Hk,Nat.le_of_succ_le Hn,R,Hq⟩,key,L⟩
    · split
      · have b := memH.branch lo (wide _) Hq
        generalize Phys.peek h q = z at b ⊢
        cases z with
        | run => exact one
        | node _ _ _ _ _ _ =>
          obtain ⟨_,_,_,key,L,R⟩ := b
          exact ⟨⟨Hk,Nat.le_of_succ_le Hn,Hp,L⟩,key,R⟩
      · exact one

theorem op_clip_fits (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.clip h right k n p) := by
  intro ctx
  obtain ⟨Hk,Hn,Hp⟩ : Pos (δ+1) k ∧ n ≤ σ.cap ∧ Pointer (2*σ.cap) (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_clip
  cases n with
  | zero => exact ⟨Hp,lit _⟩
  | succ n =>
    have b := memH.branch lo (wide _) Hp
    dsimp only
    generalize Phys.peek h p = z at b ⊢
    cases z with
    | run => exact ⟨Hp,lit _⟩
    | node _ _ _ _ _ _ =>
      obtain ⟨_,_,_,key,L,R⟩ := b
      have le := Nat.le_of_succ_le Hn
      dsimp only
      split
      · split
        · exact ⟨⟨Hk,le,R⟩,lit _⟩
        · split
          · exact ⟨⟨Hk,le,L⟩,key,R⟩
          · exact ⟨R,lit _⟩
      · split
        · exact ⟨⟨Hk,le,L⟩,lit _⟩
        · split
          · exact ⟨⟨Hk,le,R⟩,key,L⟩
          · exact ⟨L,lit _⟩

end Registers
end Engine
end Interval.Live
