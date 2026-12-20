module

public import DynamicLIS.SquareBooks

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

variable {b₀ quota age size slots N T : Nat} {live prefixSlots : List (Block K)}
  {liveVal copyVal : Value K}

def stepArg (ed : Edit K) (k : Nat) (x : Value K) :=
  Value.pair (editArg ed) (.pair (.nat k) x)

structure Round (b i : Nat) (ed : Edit K) (ws : List K) (x y z : Value K)
    (k : Nat) (part : List K) (p q : Value K) : Prop where
  short : part.length≤2*b
  front : Runs (limit b) .zero advanceCopy (.pair (editArg ed) y) (.pair (.nat k) z)
    (firstCost b)
  serve : Runs (limit b) .zero liveCode (stepArg ed k x)
    (.pair (primaryOf b (i+1) (ed.apply ws) p) (packet (ends b i) b part)) (secondCost b)
  extend : Runs (limit b) .zero backupCode (backupArg z (ends b i) b part)
    (backupOut q (ends b i) b (ed.apply ws)) (thirdCost b)
  valid : Holds b (nextTick b i) (ed.apply ws)
    (primaryNext b i (ed.apply ws) p q) (shadowNext b i q)

theorem round_ok (hold : Holds b₀ i ws x y) (he : ed.legal (b₀*b₀) ws) :
    ∃ z k part p q,Round b₀ i ed ws x y z k part p q := by
  obtain ⟨a,live,cs,rfl,hb⟩ := hold
  have age := hb.age
  obtain ⟨hw,hw',hn,hn'⟩ := limits b₀
  obtain ⟨tail,ht,hm⟩ := hb.suffix
  have ht' : ed.legal (b₀*b₀) (word cs++tail) := ht ▸ he
  have hsf := hb.maxShadow.mono (show 2*b₀+i≤3*b₀ by omega)
  obtain ⟨z,hz,hz'⟩ := front_run (self:=.zero) hb.copy hb.shadowChain hsf ht' hn hw
  have hf := front_spec hb.shadowChain hb.maxShadow ht' hn
  obtain ⟨ys,hy,hlen⟩ := hf.rest
  rw [←ht] at hy
  let updated := updatePrefix (depth b₀) cs ed
  let k := (word updated).length
  let part := ys.take (2*b₀)
  have whole := Edit.length_le he
  have hcut : k+ys.length=(ed.apply ws).length := by rw [hy,List.length_append]
  have hcopy : chunk (ed.apply ws) k (2*b₀)=part := by
    rw [hy,chunk]
    exact congrArg (List.take (2*b₀)) (List.drop_left (l₁:=word updated) (l₂:=ys))
  have he' : ed.legal (b₀*b₀) (word live) := by rw [hb.text];exact he
  have hc := hb.maxLive.mono (show 3*b₀+i≤4*b₀ by omega)
  obtain ⟨p,hp,hp'⟩ := live_run (self:=.zero) hb.live hb.chain hc hb.size he'
    hn hw age hw' (k:=k) (by rw [hb.text];omega)
  rw [hb.text,hcopy] at hp
  have live' := applyEdit_spec hb.chain (by rw [hb.size];omega) hb.maxLive hn he'
  have len := live'.growth.slots.trans hb.size
  have next := live'.text.trans (congrArg ed.apply hb.text)
  have short : part.length≤2*b₀ := List.length_take_le _ _
  have short' : part.length≤ys.length := by unfold part;rw [List.length_take];omega
  have ready : updated.length=i := hf.size.trans hb.slots
  have hpfx : 3*((word updated).length+part.length+1)≤limit b₀ := by
    change 3*(k+part.length+1)≤limit b₀
    omega
  have bound := Nat.lt_of_le_of_lt short hn'
  obtain ⟨q,hq,hq'⟩ := backup_ok (self:=.zero) hz' hf.linked
    (by exact Nat.le_trans (Nat.le_of_eq ready) (Nat.le_of_lt age)) bound short hpfx (ends b₀ i)
  obtain ⟨link,eq,slots⟩ := extend_spec hf.linked bound
  have mass : (ys.drop (2*b₀)).length≤(b₀-(i+1))*b₀ := by
    rw [List.length_drop];exact next_mass age (by omega)
  have ext : ed.apply ws=word (extended (depth b₀) updated part)++ys.drop (2*b₀) := by
    rw [eq,hy,List.append_assoc,List.take_append_drop]
  have small : Small (2*b₀+i+1) (extended (depth b₀) updated part) :=
    hf.small.append ((Small.nil _).cons (by rw [makeBlock_word];omega))
  have hnext := hb.renew whole hp' live'.linked len (live'.growth.small hb.maxLive) next
    hq' link (by rw [slots,ready]) small ext mass
  have hz'' := hz.weaken (front_mono (show cs.length≤b₀ by rw [hb.slots];omega))
  have flag : ends b₀ i=true → word updated++part=ed.apply ws := by
    intro hflag
    have : b₀≤i+1 := of_decide_eq_true hflag
    rw [Nat.sub_eq_zero_of_le this,Nat.zero_mul] at mass
    have nil' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero mass)
    rw [nil',List.append_nil,eq] at ext
    exact ext.symm
  have hlabel : backupOut q (ends b₀ i) b₀ (word updated++part)=
      backupOut q (ends b₀ i) b₀ (ed.apply ws) := by
    by_cases hflag : ends b₀ i=true
    · rw [flag hflag]
    · simp [backupOut,hflag]
  rw [hlabel] at hq
  exact ⟨_,_,_,_,_,short,hz'',hp,hq,hnext⟩

end DynamicLIS.Square
