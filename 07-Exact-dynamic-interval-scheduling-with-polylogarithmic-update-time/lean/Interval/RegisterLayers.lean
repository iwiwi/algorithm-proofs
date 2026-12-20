module

public import Interval.RegisterParents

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

theorem op_owns_fits (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.owns h i t p) := by
  intro ctx
  obtain ⟨Hi,Ht,Hp⟩ : i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_owns
  cases t with
  | empty => trivial
  | node =>
    obtain ⟨_,_,_,L,R⟩ := Ht
    dsimp only
    split
    · exact ⟨Hi,L,(memH.read lo p).a⟩
    · exact ⟨Hi,R,(memH.read lo p).b⟩

theorem op_collect_fits (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.collect h n p) := by
  intro ctx
  obtain ⟨Hn,Hp⟩ : n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_collect
  cases n with
  | zero => trivial
  | succ n =>
    have F := memH.layer lo p
    have le := Nat.le_of_succ_le Hn
    dsimp only
    generalize Phys.peekF h p = q at F ⊢
    cases q with
    | none => trivial
    | some b =>
      obtain ⟨rank,branch,next⟩ := F
      exact ⟨⟨memH.enough,branch.bag⟩,le,next⟩

theorem op_reframe_fits (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.reframe w path t h n p) := by
  intro ctx
  obtain ⟨Hw,Hpath,Ht,Hn,Hp⟩ : Param σ w ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_reframe
  cases n with
  | zero => exact ⟨trivial,lit _⟩
  | succ n =>
    have F := memH.layer lo p
    have le := Nat.le_of_succ_le Hn
    dsimp only
    generalize Phys.peekF h p = q at F ⊢
    cases q with
    | none => exact ⟨trivial,lit _⟩
    | some b =>
      obtain ⟨rank,branch,next⟩ := F
      exact ⟨⟨Hw,Hpath,Ht,le,next⟩,Hw,Hpath,Ht,rank,branch⟩

theorem op_evacuate_fits (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.evacuate t g h n p) := by
  intro ctx
  obtain ⟨Ht,Hn,Hp⟩ : TreeFit σ.cap t ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memG : ArrayFit σ g := bnk.sees ar.1
  rw [dispatch]
  unfold op_evacuate
  cases n with
  | zero => exact ⟨trivial,lit _⟩
  | succ n =>
    have F := memG.layer lo p
    have le := Nat.le_of_succ_le Hn
    dsimp only
    generalize Phys.peekF g p = q at F ⊢
    cases q with
    | none => exact ⟨trivial,lit _⟩
    | some b =>
      obtain ⟨rank,branch,next⟩ := F
      exact ⟨⟨Ht,le,next⟩,Ht,rank,branch⟩

theorem op_pop_fits (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.pop w t i h n p) := by
  intro ctx
  obtain ⟨Hw,Ht,Hi,Hn,Hp⟩ : Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_pop
  cases n with
  | zero => exact ⟨trivial,lit _⟩
  | succ n =>
    have F := memH.layer lo p
    have le := Nat.le_of_succ_le Hn
    dsimp only
    generalize Phys.peekF h p = q at F ⊢
    cases q with
    | none => exact ⟨trivial,lit _⟩
    | some b =>
      obtain ⟨rank,branch,next⟩ := F
      exact ⟨⟨Hi,Ht,branch.bag⟩,Hw,Ht,Hi,le,next,rank,branch⟩

theorem op_push_fits (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.push w t h r xs p) := by
  intro ctx
  obtain ⟨Hw,Ht,Hr,Hxs,Hp⟩ : Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_push
  exact ⟨⟨Hw,trivial,Ht,Hxs,memH.current lo _⟩,Hr,Hp,Nat.zero_le _⟩

theorem op_carry_fits (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.carry w t h r xs n p) := by
  intro ctx
  obtain ⟨Hw,Ht,Hr,Hxs,Hn,Hp⟩ : Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [dispatch]
  unfold op_carry
  cases n with
  | zero => exact ⟨Hw,Ht,Hr,Hxs,Hp⟩
  | succ n =>
    have F := memH.layer lo p
    have le := Nat.le_of_succ_le Hn
    dsimp only
    generalize Phys.peekF h p = q at F ⊢
    cases q with
    | none => exact ⟨Hw,Ht,Hr,Hxs,Hp⟩
    | some b =>
      obtain ⟨rank,branch,next⟩ := F
      dsimp only
      split
      · exact ⟨⟨memH.enough,branch.bag⟩,Hw,Ht,Hr,Hxs,le,next⟩
      · exact ⟨Hw,Ht,Hr,Hxs,Hp⟩

theorem k_collected_fits (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.collected h n p) out := by
  intro ctx
  obtain ⟨Hn,Hp⟩ : n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_collected
  exact ⟨⟨Hn,Hp⟩,rep⟩

theorem k_reframed_fits (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.reframed w path t rank old) out := by
  intro ctx
  obtain ⟨Hw,Hpath,Ht,Hrank,Hold⟩ : Param σ w ∧ path.length ≤ σ.cap ∧ TreeFit σ.cap t ∧ rank ≤ σ.cap ∧ RegionFit σ.cap (δ+1) old := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_reframed
  exact ⟨⟨Hw,trivial,Hpath,Ht,Hold,memV.current lo _⟩,Hrank,rep.1,rep.2⟩

theorem k_saved_fits (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.saved rank p d) out := by
  intro ctx
  obtain ⟨Hrank,Hp,Hd⟩ : rank ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ d ≤ σ.cap := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_saved
  exact ⟨memV.save _ rank out.value.out p,by regnum⟩

theorem k_evacuated_fits (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.evacuated g t rank old) out := by
  intro ctx
  obtain ⟨Ht,Hrank,Hold⟩ : TreeFit σ.cap t ∧ rank ≤ σ.cap ∧ RegionFit σ.cap (δ+1) old := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_evacuated
  exact ⟨⟨Ht,Hold,memV.current lo _⟩,Hrank,rep.1,rep.2⟩

theorem k_found_fits (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Finish σ δ (τ:=τ) (.found w t i h n p rank old) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hi,Hn,Hp,Hrank,Hold⟩ : Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ rank ≤ σ.cap ∧ RegionFit σ.cap (δ+1) old := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_found
  split
  · exact ⟨⟨Hw,trivial,Hi,Ht,Hold,memH.current lo _⟩,Hrank,Hp,Nat.zero_le _⟩
  · exact ⟨⟨Hw,Ht,Hi,Hn,Hp⟩,Hw,Ht,Hi,Hrank,Hold⟩

theorem k_popped_fits (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.popped w t i rank old) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hi,Hrank,Hold⟩ : Param σ w ∧ TreeFit σ.cap t ∧ i.key ≤ σ.cap ∧ rank ≤ σ.cap ∧ RegionFit σ.cap (δ+1) old := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_popped
  exact ⟨⟨Hw,trivial,Hi,Ht,Hold,memV.current lo _⟩,Hrank,rep.1,rep.2⟩

theorem k_updated_fits (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Finish σ δ (τ:=τ) (.updated rank p d) out := by
  intro ctx
  obtain ⟨Hrank,Hp,Hd⟩ : rank ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ d ≤ σ.cap := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out.1 ∧ Pos (δ+1) out.value.out.2 ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_updated
  exact ⟨memV.save _ rank out.value.out.1 p,by regnum⟩

theorem k_carryJobs_fits (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.carryJobs w t h r xs n p) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hr,Hxs,Hn,Hp⟩ : Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap xs ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  have words : 0 + (r) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_carryJobs
  exact ⟨⟨Hxs,rep⟩,Hw,Ht,by regnum,Hn,Hp⟩

theorem k_carryNext_fits (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.carryNext w t h r n p) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hr,Hn,Hp⟩ : Param σ w ∧ TreeFit σ.cap t ∧ r ≤ σ.cap ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_carryNext
  exact ⟨Hw,Ht,Hr,rep,Hn,Hp⟩

end Registers
end Engine
end Interval.Live
