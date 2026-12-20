module

public import Interval.RegisterAssembly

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

theorem op_point_fits (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.point h x n p) := by
  intro ctx
  obtain ⟨Hx,Hn,Hp⟩ : Pos (δ+1) x ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_point
  cases n with
  | zero => exact (memH.edge lo (Nat.le_refl _) Hp).1
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = zt at b ⊢
    cases zt with
    | run v => exact b
    | node _ _ _ k l r =>
      obtain ⟨_,_,_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hx,le,L⟩
      · exact ⟨Hx,le,R⟩

theorem op_inverse_fits (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Start σ δ (τ:=τ) (.inverse h k z n p a) := by
  intro ctx
  obtain ⟨Hk,Hz,Hn,Hp,Ha⟩ : k ≤ 2*σ.cap ∧ Pos (δ+1) z ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ Pos (δ+1) a := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_inverse
  cases n with
  | zero =>
    dsimp only
    split
    · exact Hz
    · exact Ha
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = zt at b ⊢
    cases zt with
    | run v =>
      cases v with
      | some => exact Ha
      | none =>
        dsimp only
        split
        · exact Hz
        · exact Ha
    | node _ _ _ k l r =>
      obtain ⟨_,_,_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hk,Hz,le,L,Ha⟩
      · exact ⟨Hk,Hz,le,R,K⟩

theorem op_suffix_fits (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Start σ δ (τ:=τ) (.suffix h x n p a) := by
  intro ctx
  obtain ⟨Hx,Hn,Hp,Ha⟩ : Pos (δ+1) x ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ Label σ.cap (δ+1) a := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_suffix
  cases n with
  | zero => exact Label.pick (memH.edge lo (Nat.le_refl _) Hp).1 Ha
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = zt at b ⊢
    cases zt with
    | run v => exact Label.pick b Ha
    | node _ _ _ k l r =>
      obtain ⟨_,_,_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hx,le,L,Label.pick (memH.edge lo (Nat.le_refl _) R).2 Ha⟩
      · exact ⟨Hx,le,R,Ha⟩

theorem op_prefixPart_fits (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) :
    Start σ δ (τ:=τ) (.prefixPart h x n p a) := by
  intro ctx
  obtain ⟨Hx,Hn,Hp,Ha⟩ : Pos (δ+1) x ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ Label σ.cap (δ+1) a := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_prefixPart
  cases n with
  | zero => exact Label.pick Ha (memH.edge lo (Nat.le_refl _) Hp).1
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = zt at b ⊢
    cases zt with
    | run v => exact Label.pick Ha b
    | node _ _ _ k l r =>
      obtain ⟨_,_,_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hx,le,L,Ha⟩
      · exact ⟨Hx,le,R,Label.pick Ha (memH.edge lo (Nat.le_refl _) L).2⟩

theorem op_span_fits (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.span h x y n p) := by
  intro ctx
  obtain ⟨Hx,Hy,Hn,Hp⟩ : Pos (δ+1) x ∧ Pos (δ+1) y ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_span
  cases n with
  | zero => exact (memH.edge lo (Nat.le_refl _) Hp).1
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = zt at b ⊢
    cases zt with
    | run v => exact b
    | node _ _ _ k l r =>
      obtain ⟨_,_,_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hx,Hy,le,L⟩
      · split
        · exact ⟨⟨Hx,le,L,trivial⟩,Hy,le,R⟩
        · exact ⟨Hx,Hy,le,R⟩

theorem op_locate_fits (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.locate h x n p) := by
  intro ctx
  obtain ⟨Hx,Hn,Hp⟩ : Pos (δ+1) x ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_locate
  cases n with
  | zero => trivial
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.locator lo Hp
    dsimp only
    generalize Phys.peekD h p = zt at b ⊢
    cases zt with
    | blank => trivial
    | job y t =>
      dsimp only
      split
      · exact b.2
      · trivial
    | node _ k l r =>
      obtain ⟨_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hx,le,L⟩
      · exact ⟨Hx,le,R⟩

theorem op_earlier_fits (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) :
    Start σ δ (τ:=τ) (.earlier h y n p a) := by
  intro ctx
  obtain ⟨Hy,Hn,Hp,Ha⟩ : Pos (δ+1) y ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ Pos (δ+1) a := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_earlier
  cases n with
  | zero => exact Ha
  | succ n =>
    have le := Nat.le_of_succ_le Hn
    have b := memH.locator lo Hp
    dsimp only
    generalize Phys.peekD h p = zt at b ⊢
    cases zt with
    | blank => exact later_fit Ha (pos_bot _)
    | job x t =>
      dsimp only
      split
      · exact later_fit Ha b.1
      · exact later_fit Ha (pos_bot _)
    | node _ k l r =>
      obtain ⟨_,K,L,R⟩ := b
      dsimp only
      split
      · exact ⟨Hy,le,R,later_fit Ha (memH.fence lo L)⟩
      · exact ⟨Hy,le,L,Ha⟩

end Registers
end Engine
end Interval.Live
