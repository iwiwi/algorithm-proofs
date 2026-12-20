module

public import Interval.RegisterLayers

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

theorem op_lookup_fits (s : Slots τ) (d : Nat) (k : Nat) :
    Start σ δ (τ:=τ) (.lookup s d k) := by
  intro ctx
  obtain ⟨Hs,Hd,Hk⟩ : SlotsFit σ.cap s ∧ d ≤ σ.bits ∧ k ≤ σ.cap := ctx.args
  rw [dispatch]
  unfold op_lookup
  cases d with
  | zero => exact Hs.item
  | succ d =>
    have step := Nat.le_of_succ_le Hd
    dsimp only
    split
    · exact ⟨Hs.left,step,Hk⟩
    · exact ⟨Hs.right,step,Nat.le_trans (Nat.sub_le ..) Hk⟩

theorem op_assign_fits (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) :
    Start σ δ (τ:=τ) (.assign s v d k) := by
  intro ctx
  obtain ⟨Hs,Hv,Hd,Hk⟩ : SlotsFit σ.cap s ∧ ItemFit (τ:=τ) σ.cap v ∧ d ≤ σ.bits ∧ k ≤ σ.cap := ctx.args
  rw [dispatch]
  unfold op_assign
  cases d with
  | zero => exact item (lit _) Hv
  | succ d =>
    have step := Nat.le_of_succ_le Hd
    dsimp only
    split
    · exact ⟨⟨Hs.left,Hv,step,Hk⟩,Hs.right⟩
    · exact ⟨⟨Hs.right,Hv,step,Nat.le_trans (Nat.sub_le ..) Hk⟩,Hs.left⟩

theorem op_tabulate_fits (w : Params) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.tabulate w xs) := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_tabulate
  cases xs with
  | nil => exact ⟨Nat.zero_le _,trivial⟩
  | cons => exact ⟨⟨Hw,Hxs.2⟩,Hw,Hxs.1⟩

theorem op_bisect_fits (d : Nat) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.bisect d xs) := by
  intro ctx
  obtain ⟨Hd,Hxs⟩ : d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_bisect
  cases d with
  | zero => exact ⟨trivial,Hxs⟩
  | succ d =>
    cases xs with
    | nil => exact ⟨trivial,trivial⟩
    | cons => exact ⟨⟨Nat.le_of_succ_le Hd,Hxs.2⟩,Hxs.1⟩

theorem op_weave_fits (xs : Jobs τ) (ys : Jobs τ) :
    Start σ δ (τ:=τ) (.weave xs ys) := by
  intro ctx
  obtain ⟨Hxs,Hys⟩ : JobsFit (τ:=τ) σ.cap xs ∧ JobsFit (τ:=τ) σ.cap ys := ctx.args
  rw [dispatch]
  unfold op_weave
  cases xs with
  | nil => cases ys <;> exact Hys
  | cons i xs =>
    cases ys with
    | nil => exact Hxs
    | cons j ys =>
      dsimp only
      split
      · exact ⟨⟨Hxs.2,Hys⟩,Hxs.1⟩
      · exact ⟨⟨Hxs,Hys.2⟩,Hys.1⟩

theorem op_sort_fits (d : Nat) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.sort d xs) := by
  intro ctx
  obtain ⟨Hd,Hxs⟩ : d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_sort
  have len : xs.length + 2 ≤ σ.cap := ctx.space
  cases d with
  | zero => exact Hxs
  | succ d =>
    cases xs with
    | nil => trivial
    | cons i xs =>
      cases xs with
      | nil => exact Hxs
      | cons j ys =>
        have le : ((i::j::ys).length+1)/2 ≤ σ.cap := by omega
        exact ⟨⟨le,Hxs⟩,Nat.le_of_succ_le Hd⟩

theorem op_map_fits (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.map xs) := by
  intro ctx
  have Hxs : JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_map
  cases xs with
  | nil => trivial
  | cons i xs => exact ⟨Hxs.2,token (τ:=τ) (i:=i) Hxs.1⟩

theorem op_split_fits (d : Nat) (xs : Toks τ) :
    Start σ δ (τ:=τ) (.split d xs) := by
  intro ctx
  obtain ⟨Hd,Hxs⟩ : d ≤ σ.cap ∧ ToksFit σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_split
  cases d with
  | zero => exact ⟨trivial,Hxs⟩
  | succ d =>
    cases xs with
    | nil => exact ⟨trivial,trivial⟩
    | cons => exact ⟨⟨Nat.le_of_succ_le Hd,Hxs.2⟩,Hxs.1⟩

theorem op_select_fits (d : Nat) (xs : Toks τ) :
    Start σ δ (τ:=τ) (.select d xs) := by
  intro ctx
  obtain ⟨Hd,Hxs⟩ : d ≤ σ.cap ∧ ToksFit σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_select
  have len : xs.length + 2 ≤ σ.cap := ctx.space
  cases d with
  | zero => trivial
  | succ d =>
    cases xs with
    | nil => trivial
    | cons i xs =>
      have le : (i::xs).length/2 ≤ σ.cap := by omega
      exact ⟨⟨le,Hxs⟩,Nat.le_of_succ_le Hd⟩

theorem op_flatten_fits (t : Tree τ) :
    Start σ δ (τ:=τ) (.flatten t) := by
  intro ctx
  have Ht : TreeFit σ.cap t := ctx.args
  rw [dispatch]
  unfold op_flatten
  cases t with
  | empty => trivial
  | node =>
    obtain ⟨_,_,K,L,R⟩ := Ht
    exact ⟨L,K,R⟩

theorem op_concat_fits (xs : Toks τ) (ys : Toks τ) :
    Start σ δ (τ:=τ) (.concat xs ys) := by
  intro ctx
  obtain ⟨Hxs,Hys⟩ : ToksFit σ.cap xs ∧ ToksFit σ.cap ys := ctx.args
  rw [dispatch]
  unfold op_concat
  cases xs with
  | nil => exact Hys
  | cons => exact ⟨⟨Hxs.2,Hys⟩,Hxs.1⟩

theorem op_inject_fits (x : Token τ) (xs : Toks τ) :
    Start σ δ (τ:=τ) (.inject x xs) := by
  intro ctx
  obtain ⟨Hx,Hxs⟩ : TokenFit σ.cap x ∧ ToksFit σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_inject
  cases xs with
  | nil => exact ⟨Hx,trivial⟩
  | cons =>
    dsimp only
    split
    · exact ⟨Hx,Hxs⟩
    · exact ⟨⟨Hx,Hxs.2⟩,Hxs.1⟩

theorem op_replace_fits (t : Tree τ) (x : Token τ) :
    Start σ δ (τ:=τ) (.replace t x) := by
  intro ctx
  obtain ⟨Ht,Hx⟩ : TreeFit σ.cap t ∧ TokenFit σ.cap x := ctx.args
  rw [dispatch]
  unfold op_replace
  exact ⟨Ht,Hx⟩

theorem op_insert_fits (x : Token τ) (t : Tree τ) :
    Start σ δ (τ:=τ) (.insert x t) := by
  intro ctx
  obtain ⟨Hx,Ht⟩ : TokenFit σ.cap x ∧ TreeFit σ.cap t := ctx.args
  rw [dispatch]
  unfold op_insert
  cases t with
  | empty => exact ⟨⟨lit _,rfl,Hx,trivial,trivial⟩,Nat.zero_le _⟩
  | node =>
    have whole := Ht
    obtain ⟨_,_,K,L,R⟩ := Ht
    dsimp only
    split
    · split
      · exact ⟨⟨whole,Hx⟩,trivial⟩
      · exact ⟨⟨Hx,L⟩,K,R⟩
    · split
      · exact ⟨⟨whole,Hx⟩,trivial⟩
      · exact ⟨⟨Hx,R⟩,K,L⟩

theorem op_retire_fits (t : Tree τ) (path : Path) :
    Start σ δ (τ:=τ) (.retire t path) := by
  intro ctx
  obtain ⟨Ht,Hpath⟩ : TreeFit σ.cap t ∧ path.length ≤ σ.cap := ctx.args
  rw [dispatch]
  unfold op_retire
  cases t with
  | empty => exact Nat.zero_le _
  | node =>
    obtain ⟨_,_,K,L,R⟩ := Ht
    cases path with
    | nil => exact ⟨⟨L,Nat.zero_le _⟩,R⟩
    | cons b p =>
      have le : p.length ≤ σ.cap := Nat.le_of_succ_le Hpath
      cases b
      · exact ⟨R,le⟩
      · exact ⟨L,le⟩

theorem op_setup_fits (w : Params) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.setup w xs) := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_setup
  have len : xs.length + 2 ≤ σ.cap := ctx.space
  exact ⟨⟨Nat.le_trans (Nat.le_add_right ..) len,Hxs⟩,Hw,Hxs⟩

theorem op_route_fits (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) :
    Start σ δ (τ:=τ) (.route w t s i) := by
  intro ctx
  obtain ⟨Hw,Ht,Hs,Hi⟩ : Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap := ctx.args
  rw [dispatch]
  unfold op_route
  exact ⟨⟨token (τ:=τ) (i:=i) Hi,Ht⟩,Hw,Ht,Hs,Hi⟩

end Registers
end Engine
end Interval.Live
