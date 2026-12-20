module

public import DynamicLIS.SquareFront

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

open Jumps

variable {s s' l' r' : STree K} {a₁ a₂ a₃ a₄ o : Counts} {u' v' w' : Bundle K}
  {F G B' C' L R U V Y Z : K} {q' p' : Value K}

variable {cell other : Block K} {input output : Value K}
  {cells rest : List (Block K)} {ed : Edit K} {key : Option K}

variable {b₀ quota age size slots N T : Nat} {live shod : List (Block K)}
  {liveVal copyVal : Value K}

def ends (b i : Nat) := decide (b≤i+1)

def packet (last : Bool) (b : Nat) (ws : List K) :=
  Value.pair (.ofBool last) (.pair (.nat b) (letters ws))

def liveArg (ed : Edit K) (len b i : Nat) (ws : List K) (p : Value K) :=
  Value.pair (editArg ed) (.pair (.nat len) (primaryOf b i ws p))

def liveCode :=
  let state := hi.getR.getR
  let edit := Code.thenDo (.pair lo state.getR) editCode
  let next := Code.pair state.getL.getL (.sum state.getL.getR .one)
  let start := Code.pair (.pair next hi.getL) edit
  let fresh := Code.thenDo (.pair lo.getL hi) cache
  let b := lo.getL.getL
  let data := Code.thenDo (.pair hi (.pair lo.getR (.sum b b))) (.fix sliceBody)
  let mail := Code.pair (.le b lo.getL.getR) (.pair b data)
  Code.thenDo start (.pair fresh mail)

def liveCost (W h b : Nat) :=
  editCost W h (4*b) b+32*b+(180*b+64*(4*b+1)+90*(2*b)+7)+208

theorem live_run (hs : Slots W cells p) (hl : Linked h [] cells) (hm : Small (4*b₀) cells)
    (hc : cells.length=b₀) (he : ed.legal (b₀*b₀) (word cells))
    (hn : b₀*b₀+1<2^h) (hw : 3*(b₀*b₀+2)≤W) (ha : i<b₀) (hb : 4*b₀+1≤W)
    (hk : k≤(ed.apply (word cells)).length) :
    let ws := ed.apply (word cells)
    ∃ q,Runs W self liveCode (liveArg ed k b₀ i (word cells) p)
      (.pair (primaryOf b₀ (i+1) ws q) (packet (ends b₀ i) b₀ (chunk ws k (2*b₀))))
      (liveCost W h b₀) ∧ Slots W (applyEdit h cells ed).val q := by
  have hp : 0<cells.length := by omega
  have spec := applyEdit_spec hl hp hm hn he
  have hk' := Edit.length_le he
  obtain ⟨q,hq,hq'⟩ := edit_run (self:=self) hs hl hp hm he hn hw
  have hlen := spec.growth.slots.trans hc
  have hsub := slice_body (i:=k) (k:=b₀+b₀) hq' (spec.growth.small hm)
    (by omega) (by omega) (by omega) hb
  have cache' := cache_ok (self:=self) hq' spec.linked (by omega) b₀ (i+1)
  rw [hlen,spec.text] at hsub cache'
  rw [hc] at hq
  let e := liveArg ed k b₀ i (word cells) p
  have r' : Runs W self hi e _ 1 := .right
  have state := r'.getR.getR
  have edit := (Runs.left.pair state.getR).seq hq
  have next := state.getL.getL.pair (state.getL.getR.sum (Runs.one (by omega)) (by omega))
  have start := (next.pair r'.getL).pair edit
  let ctx := Value.pair (.pair (.pair (.nat b₀) (.nat (i+1))) (.nat k)) q
  have l'' : Runs W self lo ctx _ 1 := .left
  have r'' : Runs W self hi ctx _ 1 := .right
  have fresh := (l''.getL.pair r'').seq cache'
  have bp := l''.getL.getL
  have both := bp.sum bp (by omega)
  have cut := (r''.pair (l''.getR.pair both)).seq hsub.fix
  have mail := (bp.le l''.getL.getR (by omega)).pair (bp.pair cut)
  dsimp only
  rw [Nat.two_mul]
  exact ⟨_,(start.seq (fresh.pair mail)).weaken (by unfold liveCost sliceCost;omega),hq'⟩

end DynamicLIS.Square
