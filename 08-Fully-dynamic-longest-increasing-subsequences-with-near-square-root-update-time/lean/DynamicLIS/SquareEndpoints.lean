module

public import DynamicLIS.SquareSlice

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

def massBody :=
  let term := Code.thenDo hi .again
  Code.branch (Code.test .copy) (.sum (blockLen lo) term) .zero

theorem mass_body (hslots : Slots W cells p) (hw : 0<W) (hm : (word cells).length≤W) :
    Runs W massBody massBody p (.nat (word cells).length) (24*cells.length+7) := by
  induction hslots with
  | nil =>
    have h' : Runs W massBody .copy (.nat 0 : Value K) _ 1 := .copy
    exact h'.test_num.miss Runs.zero
  | @cons cell cells a b ha _ ih =>
    rw [word_cons,List.length_append] at hm ⊢
    have h' : Runs W massBody lo (.pair a b) _ 1 := .left
    have next := (Runs.right (y:=a)).call (ih (by omega))
    have term := (ha.raw h').getL.sum next hm
    exact ((Runs.copy.test_pair hw).hit term).weaken (by rw [List.length_cons];omega)

def reverseBody :=
  let next := Code.pair lo.getR (.pair lo.getL hi)
  Code.branch lo.test (.thenDo next .again) hi

theorem reverse_body (hw : 0<W) (xs ys : List K) :
    Runs W reverseBody reverseBody (.pair (letters xs) (letters ys)) (letters (xs.reverse++ys))
      (26*xs.length+7) := by
  induction xs generalizing ys with
  | nil =>
    have l' : Runs W reverseBody lo (.pair (letters ([] : List K)) (letters ys)) _ 1 := .left
    exact l'.test_num.miss Runs.right
  | cons A xs ih =>
    have l' : Runs W reverseBody lo (.pair (letters (A::xs)) (letters ys)) _ 1 := .left
    have next := (l'.getR.pair (l'.getL.pair Runs.right)).call (ih (A::ys))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((l'.test_pair hw).hit next).weaken (by rw [List.length_cons];omega)

def orderWord := Code.thenDo (.pair .copy .zero) (.fix reverseBody)

theorem orderWord_ok (hw : 0<W) (xs : List K) :
    Runs W self orderWord (letters xs.reverse) (letters xs) (26*xs.length+15) := by
  have hr := reverse_body hw xs.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hr
  exact ((Runs.copy.pair Runs.zero).seq hr.fix).weaken (by omega)

def primary (b i ans : Nat) (p : Value K) :=
  Value.pair (.nat ans) (.pair (.pair (.nat b) (.nat i)) p)
def primaryOf (b i : Nat) (ws : List K) (p : Value K) :=
  primary b i (tails ws).length p
def cache := Code.pair (.thenDo hi answer) .copy

theorem cache_ok (hslots : Slots W cells p) (hl : Linked h [] cells) (hw : 0<W)
    (b i : Nat) :
    Runs W self cache (.pair (.pair (.nat b) (.nat i)) p)
      (primaryOf b i (word cells) p) (32*cells.length+43) := by
  have r' : Runs W self hi (.pair (.pair (.nat b) (.nat i)) p) _ 1 := .right
  exact ((r'.seq (answer_ok hslots hl hw)).pair Runs.copy).weaken (by omega)

def bootstrap :=
  let init := Code.thenDo (.pair lo (.thenDo hi orderWord)) seedCode
  Code.thenDo (.pair (.pair lo .zero) init) cache

def bootCost (W h b : Nat) := packCost W h b b+26*(b*b)+32*b+110

theorem bootstrap_ok (hb : b₀<2^h) (hm : b₀≤W) (hw : 3*(ws.length+1)≤W)
    (hl : ws.length≤b₀*b₀) :
    ∃ p,Runs W self bootstrap (.pair (.nat b₀) (letters ws.reverse))
      (primaryOf b₀ 0 ws p) (bootCost W h b₀) ∧ Slots W (pack h b₀ b₀ [] ws).val p := by
  obtain ⟨p,hp,hs⟩ := seed_ok (self:=self) hb hm hw
  have hg := pack_spec hb hl ([] : List K)
  have hc := cache_ok (self:=self) hs hg.linked (by omega) b₀ 0
  rw [hg.text,hg.count] at hc
  have l' : Runs W self lo (.pair (.nat b₀) (letters ws.reverse)) _ 1 := .left
  have init := (l'.pair (Runs.right.seq (orderWord_ok (by omega) ws))).seq hp
  exact ⟨_,(((l'.pair Runs.zero).pair init).seq hc).weaken (by unfold bootCost;omega),hs⟩

end DynamicLIS.Square
