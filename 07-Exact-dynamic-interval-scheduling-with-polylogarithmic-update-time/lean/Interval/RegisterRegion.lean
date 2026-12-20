module

public import Interval.RegisterBatch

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

theorem op_append_fits (xs : Jobs τ) (ys : Jobs τ) :
    Start σ δ (τ:=τ) (.append xs ys) := by
  intro ctx
  obtain ⟨Hxs,Hys⟩ : JobsFit (τ:=τ) σ.cap xs ∧ JobsFit (τ:=τ) σ.cap ys := ctx.args
  rw [dispatch]
  unfold op_append
  cases xs with
  | nil => exact Hys
  | cons => exact ⟨⟨Hxs.2,Hys⟩,Hxs.1⟩

theorem op_enumerate_fits (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.enumerate h n p) := by
  intro ctx
  obtain ⟨Hn,Hp⟩ : n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_enumerate
  cases n with
  | zero => trivial
  | succ n =>
    have f := memH.owner lo Hp
    dsimp only
    generalize Phys.cargo h p = a at f ⊢
    cases a with
    | empty => trivial
    | one => exact ⟨f,trivial⟩
    | node =>
      dsimp only
      split
      · trivial
      · exact ⟨⟨Nat.le_of_succ_le Hn,f.2.1⟩,Nat.le_of_succ_le Hn,f.2.2⟩

theorem op_partition_fits (x : Token τ) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.partition x xs) := by
  intro ctx
  obtain ⟨Hx,Hxs⟩ : TokenFit σ.cap x ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_partition
  cases xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons => exact ⟨⟨Hx,Hxs.2⟩,Hxs.1⟩

theorem op_construct_fits (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Start σ δ (τ:=τ) (.construct w z t h xs s) := by
  intro ctx
  obtain ⟨Hw,Hz,Ht,Hxs,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TreeFit σ.cap t ∧ JobsFit (τ:=τ) σ.cap xs ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have lo := ctx.low
  rw [dispatch]
  unfold op_construct
  cases xs with
  | nil => exact ⟨Hs.borrow,lit _⟩
  | cons i is =>
    cases t with
    | empty => exact ⟨single (τ:=τ) (i:=i) lo Hxs.1,lit _⟩
    | node =>
      obtain ⟨_,_,K,L,R⟩ := Ht
      exact ⟨⟨K,Hxs⟩,Hw,Hz,K,L,R,Hs⟩

theorem op_rejoin_fits (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Start σ δ (τ:=τ) (.rejoin w z x h old s l r y size) := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hold,Hs,Hl,Hr,Hy,Hsize⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) old ∧ BaseFit σ.cap (δ+1) s ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ Pos (δ+1) y ∧ size ≤ σ.cap := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_rejoin
  exact ⟨⟨Hl.main.starts,Hr.main.starts⟩,Hw,Hz,Hx,(memH.view lo Hold).table,
    memH.page lo _,Hl,Hr,Hy,Hsize⟩

theorem op_revise_fits (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start σ δ (τ:=τ) (.revise w z i t h u s) := by
  intro ctx
  obtain ⟨Hw,Hz,Hi,Ht,Hu,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ RegionFit σ.cap (δ+1) u ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_revise
  cases t with
  | empty => exact ⟨(base_empty ..).borrow,center lo _,lit _⟩
  | node =>
    obtain ⟨_,_,K,L,R⟩ := Ht
    dsimp only
    split
    · exact ⟨⟨Hw,Hz,Hi,L,memH.left lo _,memH.baseL lo _⟩,Hw,Hz,K,Hu,Hs,memH.right lo _⟩
    · exact ⟨⟨Hw,K,Hi,R,memH.right lo _,memH.baseR lo _⟩,Hw,Hz,K,Hu,Hs,memH.left lo _⟩

theorem op_move_fits (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start σ δ (τ:=τ) (.move w z path t h u s) := by
  intro ctx
  obtain ⟨Hw,Hz,Hpath,Ht,Hu,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ RegionFit σ.cap (δ+1) u ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_move
  cases path with
  | nil => exact ⟨⟨memH.enough,Hu.bag⟩,Hw,Hz,Ht,Hs⟩
  | cons b p =>
    have le : p.length ≤ σ.cap := Nat.le_of_succ_le Hpath
    cases t with
    | empty => cases b <;> exact ⟨Hu,lit _⟩
    | node =>
      obtain ⟨_,_,K,L,R⟩ := Ht
      cases b with
      | true =>
        exact ⟨⟨Hw,Hz,le,L,memH.left lo _,memH.baseL lo _⟩,
          K,(memH.view lo Hu).table,memH.right lo _⟩
      | false =>
        exact ⟨⟨Hw,K,le,R,memH.right lo _,memH.baseR lo _⟩,
          K,(memH.view lo Hu).table,memH.left lo _⟩

theorem op_sweep_fits (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Start σ δ (τ:=τ) (.sweep g t h u s) := by
  intro ctx
  obtain ⟨Ht,Hu,Hs⟩ : TreeFit σ.cap t ∧ RegionFit σ.cap (δ+1) u ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memG : ArrayFit σ g := bnk.sees ar.1
  have memH : ArrayFit σ h := bnk.hot ar.2
  rw [dispatch]
  unfold op_sweep
  cases t with
  | empty =>
    have f := memG.owner lo Hu.bag
    dsimp only
    generalize Phys.cargo g u.bag = a at f ⊢
    cases a with
    | one i => exact ⟨single (τ:=τ) (i:=i) lo f,lit _⟩
    | _ => exact ⟨Hs.borrow,lit _⟩
  | node =>
    obtain ⟨_,_,K,L,R⟩ := Ht
    dsimp only
    split
    · exact ⟨Hs.borrow,lit _⟩
    · exact ⟨⟨L,memG.left lo _,memH.baseL lo _⟩,K,R,
        (memG.view lo Hu).table,memG.right lo _,memH.page lo _,memH.baseR lo _⟩

end Registers
end Engine
end Interval.Live
