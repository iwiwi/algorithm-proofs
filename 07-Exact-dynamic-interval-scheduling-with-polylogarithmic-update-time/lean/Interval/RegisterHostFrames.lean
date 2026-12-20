module

public import Interval.RegisterDictionary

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

theorem k_assignL_fits (s : Slots τ) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.assignL s) out := by
  intro ctx
  have Hs : SlotsFit σ.cap s := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  have words : nodes out + (nodes s) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_assignL
  exact ⟨show 1+nodes out+nodes s ≤ σ.cap by have := words; omega,rep.keys,Hs.keys⟩

theorem k_assignR_fits (s : Slots τ) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.assignR s) out := by
  intro ctx
  have Hs : SlotsFit σ.cap s := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  have words : nodes out + (nodes s) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_assignR
  exact ⟨show 1+nodes s+nodes out ≤ σ.cap by have := words; omega,Hs.keys,rep.keys⟩

theorem k_tabulate_fits (w : Params) (i : J τ) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.tabulate w i) out := by
  intro ctx
  obtain ⟨Hw,Hi⟩ : Param σ w ∧ i.key ≤ σ.cap := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_tabulate
  exact ⟨rep,Hi,Hw.2,Hi⟩

theorem k_bisect_fits (i : J τ) (out : Payload τ .halves) :
    Finish σ δ (τ:=τ) (.bisect i) out := by
  intro ctx
  have Hi : i.key ≤ σ.cap := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out.1 ∧ JobsFit (τ:=τ) σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_bisect
  exact ⟨⟨Hi,rep.1⟩,rep.2⟩

theorem k_cut_fits (d : Nat) (out : Payload τ .halves) :
    Finish σ δ (τ:=τ) (.cut d) out := by
  intro ctx
  have Hd : d ≤ σ.cap := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out.1 ∧ JobsFit (τ:=τ) σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_cut
  exact ⟨⟨Hd,rep.1⟩,Hd,rep.2⟩

theorem k_sortL_fits (d : Nat) (ys : Jobs τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.sortL d ys) out := by
  intro ctx
  obtain ⟨Hd,Hys⟩ : d ≤ σ.cap ∧ JobsFit (τ:=τ) σ.cap ys := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_sortL
  exact ⟨⟨Hd,Hys⟩,rep⟩

theorem k_sortR_fits (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.sortR xs) out := by
  intro ctx
  have Hxs : JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_sortR
  exact ⟨Hxs,rep⟩

theorem k_map_fits (x : Token τ) (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.map x) out := by
  intro ctx
  have Hx : TokenFit σ.cap x := ctx.args
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_map
  exact ⟨Hx,rep⟩

theorem k_split_fits (x : Token τ) (out : Payload τ .split) :
    Finish σ δ (τ:=τ) (.split x) out := by
  intro ctx
  have Hx : TokenFit σ.cap x := ctx.args
  have rep : ToksFit σ.cap out.1 ∧ ToksFit σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_split
  exact ⟨⟨Hx,rep.1⟩,rep.2⟩

theorem k_select_fits (d : Nat) (out : Payload τ .split) :
    Finish σ δ (τ:=τ) (.select d) out := by
  intro ctx
  have Hd : d ≤ σ.cap := ctx.args
  have rep : ToksFit σ.cap out.1 ∧ ToksFit σ.cap out.2 := ctx.reply
  rw [resume]
  unfold k_select
  have p := rep.2
  generalize out.2 = y at p ⊢
  cases y with
  | nil => trivial
  | cons => exact ⟨⟨Hd,rep.1⟩,Hd,p.1,p.2⟩

theorem k_selectL_fits (d : Nat) (x : Token τ) (ys : Toks τ) (out : Payload τ .tree) :
    Finish σ δ (τ:=τ) (.selectL d x ys) out := by
  intro ctx
  obtain ⟨Hd,Hx,Hys⟩ : d ≤ σ.cap ∧ TokenFit σ.cap x ∧ ToksFit σ.cap ys := ctx.args
  have rep : TreeFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_selectL
  exact ⟨⟨Hd,Hys⟩,Hx,rep⟩

theorem k_selectR_fits (x : Token τ) (l : Tree τ) (out : Payload τ .tree) :
    Finish σ δ (τ:=τ) (.selectR x l) out := by
  intro ctx
  obtain ⟨Hx,Hl⟩ : TokenFit σ.cap x ∧ TreeFit σ.cap l := ctx.args
  have rep : TreeFit σ.cap out := ctx.reply
  have words : vertices out + (vertices l) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_selectR
  exact TreeFit.fork Hx Hl rep (by have := words; omega)

theorem k_flatL_fits (x : Token τ) (r : Tree τ) (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.flatL x r) out := by
  intro ctx
  obtain ⟨Hx,Hr⟩ : TokenFit σ.cap x ∧ TreeFit σ.cap r := ctx.args
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_flatL
  exact ⟨Hr,rep,Hx⟩

theorem k_flatR_fits (xs : Toks τ) (x : Token τ) (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.flatR xs x) out := by
  intro ctx
  obtain ⟨Hxs,Hx⟩ : ToksFit σ.cap xs ∧ TokenFit σ.cap x := ctx.args
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_flatR
  exact ⟨Hxs,Hx,rep⟩

theorem k_inject_fits (x : Token τ) (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.inject x) out := by
  intro ctx
  have Hx : TokenFit σ.cap x := ctx.args
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_inject
  exact ⟨⟨Hx,rep⟩,trivial⟩

theorem k_replaced_fits (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.replaced) out := by
  intro ctx
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_replaced
  have len : out.length+0+2 ≤ σ.cap := ctx.space
  exact ⟨show out.length ≤ σ.cap by omega,rep⟩

theorem k_inserted_fits (out : Payload τ .tree) :
    Finish σ δ (τ:=τ) (.inserted) out := by
  intro ctx
  have rep : TreeFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_inserted
  exact ⟨rep,Nat.zero_le _⟩

theorem k_insertL_fits (y : Token τ) (r : Tree τ) (out : Payload τ .moved) :
    Finish σ δ (τ:=τ) (.insertL y r) out := by
  intro ctx
  obtain ⟨Hy,Hr⟩ : TokenFit σ.cap y ∧ TreeFit σ.cap r := ctx.args
  have rep : TreeFit σ.cap out.1 ∧ out.2.length ≤ σ.cap := ctx.reply
  have words : vertices out.1 + (vertices r) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_insertL
  have len : out.2.length+0+2 ≤ σ.cap := ctx.space
  have path : (true::out.2).length ≤ σ.cap := by simp; omega
  exact ⟨TreeFit.fork Hy rep.1 Hr (by have := words; omega),path⟩

theorem k_insertR_fits (y : Token τ) (l : Tree τ) (out : Payload τ .moved) :
    Finish σ δ (τ:=τ) (.insertR y l) out := by
  intro ctx
  obtain ⟨Hy,Hl⟩ : TokenFit σ.cap y ∧ TreeFit σ.cap l := ctx.args
  have rep : TreeFit σ.cap out.1 ∧ out.2.length ≤ σ.cap := ctx.reply
  have words : vertices out.1 + (vertices l) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_insertR
  have len : out.2.length+0+2 ≤ σ.cap := ctx.space
  have path : (false::out.2).length ≤ σ.cap := by simp; omega
  exact ⟨TreeFit.fork Hy Hl rep.1 (by have := words; omega),path⟩

theorem k_retire_fits (r : Tree τ) (out : Payload τ .number) :
    Finish σ δ (τ:=τ) (.retire r) out := by
  intro ctx
  have Hr : TreeFit σ.cap r := ctx.args
  have rep : out ≤ 2*σ.cap := ctx.reply
  rw [resume]
  unfold k_retire
  exact ⟨Hr,Nat.zero_le _⟩

theorem k_sorted_fits (w : Params) (xs : Jobs τ) (out : Payload τ .jobs) :
    Finish σ δ (τ:=τ) (.sorted w xs) out := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : JobsFit (τ:=τ) σ.cap out := ctx.reply
  rw [resume]
  unfold k_sorted
  exact ⟨rep,Hw,Hxs⟩

theorem k_keys_fits (w : Params) (xs : Jobs τ) (out : Payload τ .tokens) :
    Finish σ δ (τ:=τ) (.keys w xs) out := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : ToksFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_keys
  have len : out.length+xs.length+2 ≤ σ.cap := ctx.space
  exact ⟨⟨show xs.length ≤ σ.cap by omega,rep⟩,Hw,Hxs⟩

theorem k_spatial_fits (w : Params) (xs : Jobs τ) (out : Payload τ .tree) :
    Finish σ δ (τ:=τ) (.spatial w xs) out := by
  intro ctx
  obtain ⟨Hw,Hxs⟩ : Param σ w ∧ JobsFit (τ:=τ) σ.cap xs := ctx.args
  have rep : TreeFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_spatial
  exact ⟨⟨Hw,Hxs⟩,rep⟩

theorem k_dictionary_fits (t : Tree τ) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.dictionary t) out := by
  intro ctx
  have Ht : TreeFit σ.cap t := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_dictionary
  exact ⟨Ht,rep⟩

theorem k_insertedAt_fits (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) (out : Payload τ .moved) :
    Finish σ δ (τ:=τ) (.insertedAt w t s i) out := by
  intro ctx
  obtain ⟨Hw,Ht,Hs,Hi⟩ : Param σ w ∧ TreeFit σ.cap t ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap := ctx.args
  have rep : TreeFit σ.cap out.1 ∧ out.2.length ≤ σ.cap := ctx.reply
  rw [resume]
  unfold k_insertedAt
  exact ⟨⟨Ht,rep.2⟩,Hw,Hs,Hi,rep.1,rep.2⟩

theorem k_retired_fits (w : Params) (s : Slots τ) (i : J τ) (t : Tree τ) (path : Path) (out : Payload τ .number) :
    Finish σ δ (τ:=τ) (.retired w s i t path) out := by
  intro ctx
  obtain ⟨Hw,Hs,Hi,Ht,Hpath⟩ : Param σ w ∧ SlotsFit σ.cap s ∧ i.key ≤ σ.cap ∧ TreeFit σ.cap t ∧ path.length ≤ σ.cap := ctx.args
  have rep : out ≤ 2*σ.cap := ctx.reply
  rw [resume]
  unfold k_retired
  exact ⟨⟨Hs,Hi,Hw.2,Hi⟩,Ht,Hpath⟩

theorem k_assigned_fits (t : Tree τ) (path : Path) (out : Payload τ .slots) :
    Finish σ δ (τ:=τ) (.assigned t path) out := by
  intro ctx
  obtain ⟨Ht,Hpath⟩ : TreeFit σ.cap t ∧ path.length ≤ σ.cap := ctx.args
  have rep : SlotsFit σ.cap out := ctx.reply
  rw [resume]
  unfold k_assigned
  exact ⟨Ht,rep,Hpath⟩

end Registers
end Engine
end Interval.Live
