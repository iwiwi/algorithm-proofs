module

public import DynamicLIS.SquareFinish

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

def limit (b : Nat) := 16*(b+1)^2
def depth (b : Nat) := logFactor (limit b)

theorem limits (b : Nat) :
    3*(b*b+2)≤limit b ∧ 4*b+1≤limit b ∧
    b*b+1<2^depth b ∧ 2*b<2^depth b := by
  have h : limit b+1<2^depth b := Nat.lt_log2_self
  simp only [limit,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h ⊢
  omega

structure Books (b i : Nat) (ws : List K) (p q : Value K)
    (main shadow : List (Block K)) : Prop where
  age : i<b
  bound : ws.length≤b*b
  live : Slots (limit b) main p
  chain : Linked (depth b) [] main
  size : main.length=b
  maxLive : Small (3*b+i) main
  text : DynamicLIS.word main=ws
  copy : Slots (limit b) shadow q
  shadowChain : Linked (depth b) [] shadow
  slots : shadow.length=i
  maxShadow : Small (2*b+i) shadow
  suffix : ∃ tail,ws=DynamicLIS.word shadow++tail ∧ tail.length≤(b-i)*b

def Holds (b i : Nat) (ws : List K) (x y : Value K) :=
  ∃ p main shadow,x=primaryOf b i ws p ∧ Books b i ws p y main shadow

theorem Holds.bound (hs : Holds b₀ i ws x y) :
    i<b₀ ∧ ws.length≤b₀*b₀ ∧ ∃ p,x=primaryOf b₀ i ws p := by
  obtain ⟨p,_,_,he,hb⟩ := hs
  exact ⟨hb.age,hb.bound,_,he⟩

theorem Books.start (hb : 0<b₀) (hw : ws.length≤b₀*b₀)
    (hp : Slots (limit b₀) live p) (hl : Linked (depth b₀) [] live)
    (hn : live.length=b₀) (hs : Small (3*b₀) live) (he : word live=ws) :
    Books b₀ 0 ws p (.nat 0) live [] :=
  ⟨hb,hw,hp,hl,hn,hs,he,.nil,.nil,rfl,Small.nil _,
    ws,by simp,by simpa using hw⟩

def initialCost (b : Nat) := bootCost (limit b) (depth b) b
def firstCost (b : Nat) := frontCost (limit b) (depth b) (3*b) b
def secondCost (b : Nat) := liveCost (limit b) (depth b) b
def thirdCost (b : Nat) := backupCost (limit b) (depth b) b

theorem start_ok (hb : 0<b₀) (hw : ws.length≤b₀*b₀) :
    ∃ x,Runs (limit b₀) self bootstrap (.pair (.nat b₀) (letters ws.reverse)) x
      (initialCost b₀) ∧ Holds b₀ 0 ws x (.nat 0) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := limits b₀
  have hn : b₀<2^depth b₀ := by omega
  obtain ⟨p,hp,hs⟩ := bootstrap_ok (self:=self) hn (W:=limit b₀) (by omega) (by omega) hw
  have hg := pack_spec hn hw ([] : List K)
  exact ⟨_,hp,p,_,_,rfl,Books.start hb hw hs hg.linked hg.count (hg.small.mono (by omega)) hg.text⟩

theorem front_mono (hn : n≤m) : frontCost W h k n≤frontCost W h k m := by
  have := Nat.mul_le_mul_left (passCost W h+80) hn
  unfold frontCost editCost changeCostAll bridgeCost forwardCost
  omega

def nextTick (b i : Nat) := if ends b i then 0 else i+1

def primaryNext (b i : Nat) (ws : List K) (p q : Value K) :=
  if ends b i then primaryOf b 0 ws q else primaryOf b (i+1) ws p

def shadowNext (b i : Nat) (q : Value K) :=
  if ends b i then Value.nat 0 else q

theorem Books.renew
    (hold : Books b₀ i xs x y live prefixSlots)
    (hw : ws.length≤b₀*b₀)
    (lp : Slots (limit b₀) cells p) (ll : Linked (depth b₀) [] cells)
    (lc : cells.length=b₀) (ls : Small (3*b₀+i+1) cells) (le : word cells=ws)
    (sp : Slots (limit b₀) rest q) (sl : Linked (depth b₀) [] rest)
    (sc : rest.length=i+1) (ss : Small (2*b₀+i+1) rest)
    (he : ws=word rest++ys) (hm : ys.length≤(b₀-(i+1))*b₀) :
    Holds b₀ (nextTick b₀ i) ws (primaryNext b₀ i ws p q) (shadowNext b₀ i q) := by
  have hi' := hold.age
  unfold nextTick primaryNext shadowNext
  by_cases h : ends b₀ i=true
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    have := of_decide_eq_true h
    have hnil : ys=[] := by
      rw [Nat.sub_eq_zero_of_le this,Nat.zero_mul] at hm
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil,List.append_nil] at he
    exact ⟨_,_,_,rfl,Books.start (by omega) hw sp sl (by omega) (ss.mono (by omega)) he.symm⟩
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  have hh : ¬b₀≤i+1 := fun h' => h (decide_eq_true h')
  exact ⟨_,_,_,rfl,by
    rw [Nat.add_assoc] at ls ss
    exact ⟨by omega,hw,lp,ll,lc,ls,le,sp,sl,sc,ss,_,he,hm⟩⟩

end DynamicLIS.Square
