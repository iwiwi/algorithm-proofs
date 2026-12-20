module

public import Interval.RegisterHostFrames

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

theorem op_stage_fits (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) :
    Start σ δ (τ:=τ) (.stage w h s e) := by
  intro ctx
  obtain ⟨Hw,Hs,He⟩ : Param σ w ∧ CtlFit σ.cap (δ+1) s ∧ keySmall (τ:=τ) σ.n e := ctx.args
  rw [dispatch]
  unfold op_stage
  cases e with
  | put i =>
    have key := Nat.le_trans (Nat.le_of_lt (show i.key < σ.n from He)) σ.keys
    exact ⟨⟨Hw,Hs.tree,Hs.slots,key⟩,Hw,Hs.stack,key⟩
  | del k =>
    have key := Nat.le_trans (Nat.le_of_lt (show k < σ.n from He)) σ.keys
    exact ⟨⟨Hs.slots,Hw.2,key⟩,Hw,Hs⟩

theorem op_build_fits (w : Params) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.build w xs) := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_build
  exact ⟨⟨Hw,Hxs⟩,Hw,Hxs⟩

theorem op_reset_fits (w : Params) (g : Heap τ) (u : Ctl τ) :
    Start σ δ (τ:=τ) (.reset w g u) := by
  intro ctx
  obtain ⟨Hw,Hu⟩ : Param σ w ∧ CtlFit σ.cap (δ+1) u := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memG : ArrayFit σ g := bnk.sees ar.1
  rw [dispatch]
  unfold op_reset
  exact ⟨⟨memG.enough,Hu.stack⟩,Hw⟩

theorem op_refresh_fits (g : Heap τ) (u : Ctl τ) :
    Start σ δ (τ:=τ) (.refresh g u) := by
  intro ctx
  have Hu : CtlFit σ.cap (δ+1) u := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memG : ArrayFit σ g := bnk.sees ar.1
  rw [dispatch]
  unfold op_refresh
  exact ⟨⟨Hu.tree,memG.enough,Hu.stack⟩,Hu.tree,Hu.slots⟩

theorem op_width_fits (n : Nat) (d : Nat) :
    Start σ δ (τ:=τ) (.width n d) := by
  intro ctx
  obtain ⟨Hn,Hd⟩ : n ≤ σ.cap ∧ d ≤ σ.bits := ctx.args
  rw [dispatch]
  unfold op_width
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    dsimp only
    split
    · exact Nat.zero_le _
    · exact ⟨⟨Nat.le_trans (Nat.div_le_self ..) Hn,Nat.le_of_succ_le Hd⟩,trivial⟩

theorem op_read_fits (h : Heap τ) (p : Ptr τ) :
    Start σ δ (τ:=τ) (.read h p) := by
  intro ctx
  have Hp : Pointer σ.cap (δ+1) p := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_read
  exact ⟨⟨memH.page lo _,(memH.current lo p).starts,trivial⟩,trivial⟩

theorem op_init_fits (w : Params) (xs : Jobs τ) :
    Start σ δ (τ:=τ) (.init w xs) := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  rw [dispatch]
  unfold op_init
  exact ⟨⟨Hw.1.symm ▸ σ.keys,Hw.2⟩,Hw,Hxs⟩

theorem op_edit_fits (w : Params) (s : Phys.State τ) (e : Edit τ.T) :
    Start σ δ (τ:=τ) (.edit w s e) := by
  intro ctx
  obtain ⟨Hw,Hs,He⟩ : Param σ w ∧ StateFit σ.cap (δ+1) s ∧ keySmall (τ:=τ) σ.n e := ctx.args
  rw [dispatch]
  unfold op_edit
  exact ⟨⟨Hw.1.symm ▸ σ.keys,Hw.2⟩,Hw,Hs,He⟩

theorem op_query_fits (s : Phys.State τ) :
    Start σ δ (τ:=τ) (.query s) := by
  intro ctx
  have Hs : StateFit σ.cap (δ+1) s := ctx.args
  rw [dispatch]
  unfold op_query
  exact Hs.cache

theorem k_routed_fits (w : Params) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .routed) :
    Finish σ δ (τ:=τ) (.routed w h p i) out := by
  intro ctx
  obtain ⟨Hw,Hp,Hi⟩ : Param σ w ∧ Pointer σ.cap (δ+1) p ∧ i.key ≤ σ.cap := ctx.args
  have rep : TreeFit σ.cap out.1 ∧ SlotsFit σ.cap out.2.2 ∧ out.2.1.length ≤ σ.cap := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_routed
  exact ⟨⟨Hw,rep.2.2,rep.1,memH.enough,Hp⟩,Hw,rep.1,rep.2.1,⟨Hi,trivial⟩,rep.2.2⟩

theorem k_located_fits (w : Params) (h : Heap τ) (c : Ctl τ) (out : Payload τ .item) :
    Finish σ δ (τ:=τ) (.located w h c) out := by
  intro ctx
  obtain ⟨Hw,Hc⟩ : Param σ w ∧ CtlFit σ.cap (δ+1) c := ctx.args
  have rep : ItemFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_located
  cases out with
  | none => exact ⟨Hc,Nat.zero_le _⟩
  | some => exact ⟨⟨Hc.slots,trivial,Hw.2,rep⟩,Hw,Hc.tree,Hc.stack,rep⟩

theorem k_removed_fits (w : Params) (t : Tree τ) (h : Heap τ) (p : Ptr τ) (i : J τ) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.removed w t h p i) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hp,Hi⟩ : Param σ w ∧ TreeFit σ.cap t ∧ Pointer σ.cap (δ+1) p ∧ i.key ≤ σ.cap := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_removed
  exact ⟨⟨Hw,Ht,Hi,memH.enough,Hp⟩,Hw,Ht,rep,trivial,Nat.zero_le _⟩

theorem k_ready_fits (w : Params) (t : Tree τ) (s : Slots τ) (xs : Jobs τ) (path : Path) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.ready w t s xs path) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hs,Hxs,Hpath⟩ : Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ JobsFit (τ:=τ) σ.cap xs ∧ path.length ≤ σ.cap := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_ready
  exact ⟨⟨Hw,Ht,Nat.zero_le _,Hxs,memV.enough,rep.1⟩,Ht,Hs,rep.2⟩

theorem k_final_fits (t : Tree τ) (s : Slots τ) (d : Nat) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.final t s d) out := by
  intro ctx
  obtain ⟨Ht,Hs,Hd⟩ : TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ d ≤ σ.cap := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_final
  exact ⟨⟨Ht,rep.1,Hs⟩,by regnum⟩

theorem k_setup_fits (w : Params) (xs : Jobs τ) (out : Payload τ .setup) :
    Finish σ δ (τ:=τ) (.setup w xs) out := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : TreeFit σ.cap out.1 ∧ SlotsFit σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_setup
  exact ⟨⟨Hw,trivial,rep.1,Hxs,base_empty ..⟩,rep.1,rep.2,
    Nat.le_trans (Nat.add_le_add_right Hw.2 1) σ.bitcount⟩

theorem k_opened_fits (t : Tree τ) (s : Slots τ) (rank : Nat) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.opened t s rank) out := by
  intro ctx
  obtain ⟨Ht,Hs,Hrank⟩ : TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ rank ≤ σ.cap := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_opened
  exact ⟨⟨Ht,memV.save _ rank out.value.out .nil,Hs⟩,by regnum⟩

theorem k_reset_fits (w : Params) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.reset w) out := by
  intro ctx
  have Hw : Param σ w := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_reset
  exact ⟨Hw,rep⟩

theorem k_refresh_fits (t : Tree τ) (s : Slots τ) (out : Payload τ .stack) :
    Finish σ δ (τ:=τ) (.refresh t s) out := by
  intro ctx
  obtain ⟨Ht,Hs⟩ : TreeFit σ.cap t ∧ SlotsFit σ.cap s := ctx.args
  have rep : Pointer σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_refresh
  exact ⟨⟨Ht,rep.1,Hs⟩,rep.2⟩

theorem k_width_fits (out : Payload τ .depth) :
    Finish σ δ (τ:=τ) (.width) out := by
  intro ctx
  have rep : out ≤ σ.bits := ctx.reply
  have bits : out + 1 ≤ σ.bits := ctx.bits
  rw [resume]
  unfold k_width
  exact bits

theorem k_report_fits (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.report) out := by
  intro ctx
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_report
  exact same _ rep.count

theorem k_started_fits (w : Params) (xs : Jobs τ) (out : Payload τ .depth) :
    Finish σ δ (τ:=τ) (.started w xs) out := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : out ≤ σ.bits := ctx.reply
  rw [resume]
  unfold k_started
  exact ⟨⟨param_update Hw rep,Hxs⟩,trivial⟩

theorem k_staged_fits (w : Params) (s : Phys.State τ) (e : Edit τ.T) (out : Payload τ .depth) :
    Finish σ δ (τ:=τ) (.staged w s e) out := by
  intro ctx
  obtain ⟨Hw,Hs,He⟩ : Param σ w ∧ StateFit σ.cap (δ+1) s ∧ keySmall (τ:=τ) σ.n e := ctx.args
  have rep : out ≤ σ.bits := ctx.reply
  rw [resume]
  unfold k_staged
  have p := param_update Hw rep
  exact ⟨⟨p,Hs.ctl,He⟩,p,Hs.age,Hs.seed,Hs.delta⟩

theorem k_start_fits (out : Payload τ .operation) :
    Finish σ δ (τ:=τ) (.start) out := by
  intro ctx
  have rep : CtlFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_start
  exact ⟨rep.1.stack,rep.1,Nat.zero_le _,rep.2,Nat.zero_le _,Nat.zero_le _,rep.1⟩

theorem k_settle_fits (w : Params) (age : Nat) (seed : Nat) (delta : Nat) (out : Payload τ .operation) :
    Finish σ δ (τ:=τ) (.settle w age seed delta) out := by
  intro ctx
  obtain ⟨Hw,Hage,Hseed,Hdelta⟩ : Param σ w ∧ age ≤ σ.cap ∧ seed ≤ σ.cap ∧ delta ≤ σ.cap := ctx.args
  have rep : CtlFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (age+seed+delta) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_settle
  have e : age+1 ≤ σ.cap := by have := words; omega
  have p : delta+out.value.heap ≤ σ.cap := by omega
  dsimp only
  split
  · split
    · exact ⟨rep.1.stack,rep.1,e,Hseed,p,Nat.zero_le _,rep.1⟩
    · exact ⟨rep.1,e,memV.length,rep.1⟩
  · exact ⟨⟨Hw,rep.1⟩,Nat.zero_le _,memV.length,rep.1⟩

theorem k_install_fits (age : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .operation) :
    Finish σ δ (τ:=τ) (.install age dropped mid retired) out := by
  intro ctx
  obtain ⟨Hage,Hdropped,Hmid⟩ : age ≤ σ.cap ∧ dropped ≤ σ.cap ∧ CtlFit σ.cap (δ+1) mid := ctx.args
  have rep : CtlFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_install
  exact ⟨rep.1.stack,rep.1,Hage,rep.2,Nat.zero_le _,Hdropped,Hmid⟩

theorem k_finish_fits (h : Heap τ) (c : Ctl τ) (age : Nat) (seed : Nat) (delta : Nat) (dropped : Nat) (mid : Ctl τ) (retired : Bool) (out : Payload τ .number) :
    Finish σ δ (τ:=τ) (.finish h c age seed delta dropped mid retired) out := by
  intro ctx
  obtain ⟨Hc,Hage,Hseed,Hdelta,Hdropped,Hmid⟩ : CtlFit σ.cap (δ+1) c ∧ age ≤ σ.cap ∧ seed ≤ σ.cap ∧ delta ≤ σ.cap ∧ dropped ≤ σ.cap ∧ CtlFit σ.cap (δ+1) mid := ctx.args
  have rep : out ≤ 2*σ.cap := ctx.reply
  rw [resume]
  unfold k_finish
  exact ⟨⟨Hc,Hage,Hseed,Hdelta,rep⟩,Hmid,Hdropped⟩

end Registers
end Engine
end Interval.Live
