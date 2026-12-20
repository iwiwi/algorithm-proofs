module

public import Interval.RegisterRegion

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

theorem k_cons_fits (i : J τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.cons i) out := by
  intro ctx
  have Hi : i.key ≤ σ.cap := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_cons
  exact ⟨Hi,rep⟩

theorem k_listedL_fits (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.listedL h n p) out := by
  intro ctx
  obtain ⟨Hn,Hp⟩ : n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_listedL
  exact ⟨⟨Hn,Hp⟩,rep⟩

theorem k_listedR_fits (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.listedR xs) out := by
  intro ctx
  have Hxs : JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_listedR
  exact ⟨Hxs,rep⟩

theorem k_partition_fits (i : J τ) (left : Bool) (out : Payload τ .halves) :
    Finish σ δ (τ:=τ) (.partition i left) out := by
  intro ctx
  have Hi : i.key ≤ σ.cap := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out.1 ∧ JobsFit (τ:=τ) σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_partition
  split
  · exact ⟨⟨Hi,rep.1⟩,rep.2⟩
  · exact ⟨rep.1,Hi,rep.2⟩

theorem k_divide_fits (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .halves) :
    Finish σ δ (τ:=τ) (.divide w z x l r h s) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hl,Hr,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ TreeFit σ.cap l ∧ TreeFit σ.cap r ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out.1 ∧ JobsFit (τ:=τ) σ.cap out.2 := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_divide
  exact ⟨⟨Hw,Hz,Hl,rep.1,memH.baseL lo _⟩,Hw,Hz,Hx,Hr,rep.2,memH.page lo _,memH.baseR lo _⟩

theorem k_madeL_fits (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.madeL w z x r ys base s) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hr,Hys,Hbase,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ TreeFit σ.cap r ∧ JobsFit (τ:=τ) σ.cap ys ∧ Pointer σ.cap (δ+1) base ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_madeL
  exact ⟨⟨Hw,Hx,Hr,Hys,Hs⟩,Hw,Hz,Hx,rep.1,Hbase,rep.2⟩

theorem k_madeR_fits (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.madeR w z x l base d) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hl,Hbase,Hd⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) l ∧ Pointer σ.cap (δ+1) base ∧ d ≤ σ.cap := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_madeR
  exact ⟨⟨Hl.main.starts,rep.1.main.starts⟩,Hw,Hz,Hx,Hl,rep.1,Hbase,by regnum⟩

theorem k_height_fits (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .flag) :
    Finish σ δ (τ:=τ) (.height w z x h l r base d) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hl,Hr,Hbase,Hd⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ Pointer σ.cap (δ+1) base ∧ d ≤ σ.cap := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_height
  exact ⟨⟨Hw,cutoff lo _,array_initial Hbase.wide,
    ⟨memH.view lo Hl,memH.view lo Hr,trivial⟩⟩,Hx,Hl,Hr,Hd⟩

theorem k_makeNode_fits (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .table) :
    Finish σ δ (τ:=τ) (.makeNode x l r d) out := by
  intro ctx
  obtain ⟨Hx,Hl,Hr,Hd⟩ : TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ d ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_makeNode
  exact ⟨memV.parent _ x out.value.out l r,by regnum⟩

theorem k_newHeight_fits (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .flag) :
    Finish σ δ (τ:=τ) (.newHeight w z x h a base l r y size) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Ha,Hbase,Hl,Hr,Hy,Hsize⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ PairFit σ.cap (δ+1) a ∧ Pointer σ.cap (δ+1) base ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ Pos (δ+1) y ∧ size ≤ σ.cap := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.hot ar
  rw [resume]
  unfold k_newHeight
  exact ⟨⟨Hw,cutoff lo _,⟨Ha.wide,Hbase.wide⟩,
    ⟨memH.view lo Hl,memH.view lo Hr,⟨Ha.full,Hy⟩⟩⟩,Hx,Hl,Hr,Hy,Hsize⟩

theorem k_repaired_fits (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .table) :
    Finish σ δ (τ:=τ) (.repaired x l r y size) out := by
  intro ctx
  obtain ⟨Hx,Hl,Hr,Hy,Hsize⟩ : TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ Pos (δ+1) y ∧ size ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (size) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_repaired
  exact ⟨memV.parent _ x out.value.out l r,Hy,by regnum⟩

theorem k_editL_fits (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (out : Payload τ .revision) :
    Finish σ δ (τ:=τ) (.editL h w z x old s right) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hold,Hs,Hright⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) old ∧ BaseFit σ.cap (δ+1) s ∧ RegionFit σ.cap (δ+1) right := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out.1 ∧ Pos (δ+1) out.value.out.2 ∧ out.value.heap ≤ σ.cap := ctx.reply
  have lo := ctx.low
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [resume]
  unfold k_editL
  have f := memH.view lo Hright
  exact ⟨⟨f.table.full,f.starts,rep.2.1⟩,Hw,Hz,Hx,Hold,Hs,rep.1,Hright,rep.2.2⟩

theorem k_editPoint_fits (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .value) :
    Finish σ δ (τ:=τ) (.editPoint w z x h old s l r d) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hold,Hs,Hl,Hr,Hd⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) old ∧ BaseFit σ.cap (δ+1) s ∧ RegionFit σ.cap (δ+1) l ∧ RegionFit σ.cap (δ+1) r ∧ d ≤ σ.cap := ctx.args
  have rep : Val σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_editPoint
  exact ⟨Hw,Hz,Hx,Hold,Hs,Hl,Hr,rep.last,Hd⟩

theorem k_editR_fits (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (out : Payload τ .revision) :
    Finish σ δ (τ:=τ) (.editR w z x old s left) out := by
  intro ctx
  obtain ⟨Hw,Hz,Hx,Hold,Hs,Hleft⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TokenFit σ.cap x ∧ RegionFit σ.cap (δ+1) old ∧ BaseFit σ.cap (δ+1) s ∧ RegionFit σ.cap (δ+1) left := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out.1 ∧ Pos (δ+1) out.value.out.2 ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_editR
  exact ⟨Hw,Hz,Hx,Hold,Hs,Hleft,rep.1,rep.2.1,rep.2.2⟩

theorem k_rebuild_fits (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.rebuild w z t h s) out := by
  intro ctx
  obtain ⟨Hw,Hz,Ht,Hs⟩ : Param σ w ∧ FenceFit σ.cap z ∧ TreeFit σ.cap t ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_rebuild
  exact ⟨Hw,Hz,Ht,rep,Hs⟩

theorem k_moveL_fits (x : Token τ) (old : Two τ) (right : Rgn τ) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.moveL x old right) out := by
  intro ctx
  obtain ⟨Hx,Hold,Hright⟩ : TokenFit σ.cap x ∧ PairFit σ.cap (δ+1) old ∧ RegionFit σ.cap (δ+1) right := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_moveL
  exact ⟨memV.parent _ x old out.value.out right,by regnum⟩

theorem k_moveR_fits (x : Token τ) (old : Two τ) (left : Rgn τ) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.moveR x old left) out := by
  intro ctx
  obtain ⟨Hx,Hold,Hleft⟩ : TokenFit σ.cap x ∧ PairFit σ.cap (δ+1) old ∧ RegionFit σ.cap (δ+1) left := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (0) + 2 ≤ σ.cap := ctx.words
  obtain ⟨_,bnk,ar,val⟩ := ctx.banks
  have memV : ArrayFit σ out.mem := bnk.hot val
  rw [resume]
  unfold k_moveR
  exact ⟨memV.parent _ x old left out.value.out,by regnum⟩

theorem k_sweepL_fits (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.sweepL g x r old rest base s) out := by
  intro ctx
  obtain ⟨Hx,Hr,Hold,Hrest,Hbase,Hs⟩ : TokenFit σ.cap x ∧ TreeFit σ.cap r ∧ PairFit σ.cap (δ+1) old ∧ RegionFit σ.cap (δ+1) rest ∧ Pointer σ.cap (δ+1) base ∧ BaseFit σ.cap (δ+1) s := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_sweepL
  exact ⟨⟨Hr,Hrest,Hs⟩,Hx,Hold,Hbase,rep.1,rep.2⟩

theorem k_sweepR_fits (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (out : Payload τ .region) :
    Finish σ δ (τ:=τ) (.sweepR g x old base left d) out := by
  intro ctx
  obtain ⟨Hx,Hold,Hbase,Hleft,Hd⟩ : TokenFit σ.cap x ∧ PairFit σ.cap (δ+1) old ∧ Pointer σ.cap (δ+1) base ∧ RegionFit σ.cap (δ+1) left ∧ d ≤ σ.cap := ctx.args
  have rep : RegionFit σ.cap (δ+1) out.value.out ∧ out.value.heap ≤ σ.cap := ctx.reply
  have words : out.value.heap + (d) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_sweepR
  exact ⟨⟨Hold,Hbase⟩,Hx,Hleft,rep.1,by regnum⟩

end Registers
end Engine
end Interval.Live
