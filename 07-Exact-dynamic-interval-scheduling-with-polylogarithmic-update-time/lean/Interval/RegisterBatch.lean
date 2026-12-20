module

public import Interval.RegisterJoin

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

theorem op_emit_fits (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) :
    Start σ δ (τ:=τ) (.emit h test n a b rest) := by
  intro ctx
  obtain ⟨Htest,Hn,Ha,Hb,Hrest⟩ : TestFit σ.cap (δ+1) test ∧ n ≤ σ.cap ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ CommandsFit (2*σ.cap) (δ+1) rest := ctx.args
  rw [dispatch]
  unfold op_emit
  cases n with
  | zero => exact ⟨Hrest,Nat.zero_le _,Nat.zero_le _⟩
  | succ n =>
    have e := Nat.le_of_succ_le Hn
    have old := Htest.old
    dsimp only
    unfold choose
    generalize test.prior = p at old ⊢
    cases p with
    | none => exact ⟨⟨Htest.left,Htest.right,Ha,Hb⟩,Htest,e,Ha,Hb,Hrest⟩
    | some pp =>
      cases pp
      exact ⟨⟨Htest.left,Htest.right,old.1,old.2,Ha,Hb⟩,Htest,e,Ha,Hb,Hrest⟩

theorem op_send_fits (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) :
    Start σ δ (τ:=τ) (.send h a n p rest) := by
  intro ctx
  obtain ⟨Ha,Hn,Hp,Hrest⟩ : Pos (δ+1) a ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p ∧ CommandsFit (2*σ.cap) (δ+1) rest := ctx.args
  have lo := ctx.low
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memH : ArrayFit σ h := bnk.sees ar
  rw [dispatch]
  unfold op_send
  cases n with
  | zero => exact ⟨Hrest,Nat.zero_le _,lit _⟩
  | succ n =>
    have j := Nat.le_of_succ_le Hn
    have b := memH.branch lo (Nat.le_refl _) Hp
    dsimp only
    generalize Phys.peek h p = q at b ⊢
    cases q with
    | run v => exact ⟨⟨Ha,saying (Label.up (r:=v) b (wide σ)),Hrest⟩,lit _,lit _⟩
    | node =>
      obtain ⟨_,_,_,x,L,R⟩ := b
      exact ⟨⟨x,j,R,Hrest⟩,Ha,j,L⟩

theorem op_plan_fits (d : Nat) (n : Nat) (xs : Commands τ) :
    Start σ δ (τ:=τ) (.plan d n xs) := by
  intro ctx
  obtain ⟨Hd,Hn,Hxs⟩ : d ≤ σ.cap ∧ n ≤ σ.cap ∧ CommandsFit (2*σ.cap) (δ+1) xs := ctx.args
  have words : 0 + 2 ≤ σ.cap := ctx.words
  rw [dispatch]
  unfold op_plan
  cases d with
  | zero => exact ⟨trivial,Hxs,lit _⟩
  | succ d =>
    dsimp only
    split
    · exact ⟨Hxs.head.2.1,Hxs.head.2.2,lit _⟩
    · exact ⟨⟨Nat.le_of_succ_le Hd,by omega,Hxs⟩,Nat.le_of_succ_le Hd,by regnum⟩

theorem op_compile_fits (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) :
    Start σ δ (τ:=τ) (.compile h s copy xs) := by
  intro ctx
  obtain ⟨Hs,Hxs⟩ : SourceFit (2*σ.cap) (δ+1) s ∧ BatchFit σ.cap (δ+1) xs := ctx.args
  rw [dispatch]
  unfold op_compile
  exact ⟨⟨Hxs.leaves,Hxs.leaves,Hxs.list⟩,Hs,Hxs.time⟩

theorem op_repair_fits (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) :
    Start σ δ (τ:=τ) (.repair h w x s test yes) := by
  intro ctx
  obtain ⟨Hw,Hx,Hs,Htest⟩ : Param σ w ∧ Pos (δ+1) x ∧ SourceFit (2*σ.cap) (δ+1) s ∧ TestFit σ.cap (δ+1) test := ctx.args
  rw [dispatch]
  unfold op_repair
  split
  · have f : fuel w ≤ σ.cap := by rw [fuel,Hw.1]; exact σ.room
    exact ⟨⟨Htest,f,trivial,Hx,trivial⟩,Hs⟩
  · exact ⟨blank ..,Nat.zero_le _⟩

theorem op_copy_fits (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) :
    Start σ δ (τ:=τ) (.copy g h m base) := by
  intro ctx
  obtain ⟨Hm,Hbase⟩ : PairFit σ.cap (δ+1) m ∧ Pointer σ.cap (δ+1) base := ctx.args
  obtain ⟨_,bnk,ar⟩ := ctx.banks
  have memG : ArrayFit σ g := bnk.sees ar.1
  rw [dispatch]
  unfold op_copy
  split
  · exact ⟨⟨trivial,memG.enough,Hm.mask,trivial⟩,array_initial Hbase.wide⟩
  · exact ⟨blank ..,Nat.zero_le _⟩

theorem k_choice_fits (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) (out : Payload τ .choice) :
    Finish σ δ (τ:=τ) (.choice h test n a b rest) out := by
  intro ctx
  obtain ⟨Htest,Hn,Ha,Hb,Hrest⟩ : TestFit σ.cap (δ+1) test ∧ n ≤ σ.cap ∧ Pos (δ+1) a ∧ Pos (δ+1) b ∧ CommandsFit (2*σ.cap) (δ+1) rest := ctx.args
  have rep : ChoiceFit (2*σ.cap) (δ+1) out := ctx.reply
  rw [resume]
  unfold k_choice
  cases out with
  | use => exact ⟨⟨Ha,rep,Hrest⟩,lit _,Nat.zero_le _⟩
  | cut => exact ⟨⟨Htest,Hn,rep,Hb,Hrest⟩,Htest,Hn,Ha,rep⟩

theorem k_emitR_fits (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (k : Point τ) (out : Payload τ .batch) :
    Finish σ δ (τ:=τ) (.emitR h test n a k) out := by
  intro ctx
  obtain ⟨Htest,Hn,Ha,Hk⟩ : TestFit σ.cap (δ+1) test ∧ n ≤ σ.cap ∧ Pos (δ+1) a ∧ Pos (δ+1) k := ctx.args
  have rep : BatchFit σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_emitR
  exact ⟨⟨Htest,Hn,Ha,prev Hk,rep.list⟩,rep.leaves⟩

theorem k_emitL_fits (r : Nat) (out : Payload τ .batch) :
    Finish σ δ (τ:=τ) (.emitL r) out := by
  intro ctx
  have Hr : r ≤ σ.cap := ctx.args
  have rep : BatchFit σ.cap (δ+1) out := ctx.reply
  have words : out.leaves + out.time + (r) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_emitL
  exact ⟨rep.list,by regnum,Nat.zero_le _⟩

theorem k_sendR_fits (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (out : Payload τ .batch) :
    Finish σ δ (τ:=τ) (.sendR h a n p) out := by
  intro ctx
  obtain ⟨Ha,Hn,Hp⟩ : Pos (δ+1) a ∧ n ≤ σ.cap ∧ Pointer σ.cap (δ+1) p := ctx.args
  have rep : BatchFit σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_sendR
  exact ⟨⟨Ha,Hn,Hp,rep.list⟩,rep.leaves,rep.time⟩

theorem k_sendL_fits (r : Nat) (d : Nat) (out : Payload τ .batch) :
    Finish σ δ (τ:=τ) (.sendL r d) out := by
  intro ctx
  obtain ⟨Hr,Hd⟩ : r ≤ σ.cap ∧ d ≤ σ.cap := ctx.args
  have rep : BatchFit σ.cap (δ+1) out := ctx.reply
  have words : out.leaves + out.time + (r+d) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_sendL
  exact ⟨rep.list,by regnum,by regnum⟩

theorem k_planL_fits (d : Nat) (n : Nat) (out : Payload τ .median) :
    Finish σ δ (τ:=τ) (.planL d n) out := by
  intro ctx
  obtain ⟨Hd,Hn⟩ : d ≤ σ.cap ∧ n ≤ σ.cap := ctx.args
  have rep : MedianFit σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_planL
  exact ⟨⟨Hd,Hn,rep.rest⟩,rep.rest.head.1,rep.plan,rep.ticks⟩

theorem k_planR_fits (k : Point τ) (l : Plan τ) (d : Nat) (out : Payload τ .median) :
    Finish σ δ (τ:=τ) (.planR k l d) out := by
  intro ctx
  obtain ⟨Hk,Hl,Hd⟩ : Pos (δ+1) k ∧ PlanFit (2*σ.cap) (δ+1) l ∧ d ≤ σ.cap := ctx.args
  have rep : MedianFit σ.cap (δ+1) out := ctx.reply
  have words : 2*out.ticks + (2*d) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_planR
  exact ⟨⟨Hk,Hl,rep.plan⟩,rep.rest,by regnum⟩

theorem k_planned_fits (h : Heap τ) (s : Sources τ) (copy : Bool) (time : Nat) (out : Payload τ .median) :
    Finish σ δ (τ:=τ) (.planned h s copy time) out := by
  intro ctx
  obtain ⟨Hs,Htime⟩ : SourceFit (2*σ.cap) (δ+1) s ∧ time ≤ σ.cap := ctx.args
  have rep : MedianFit σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_planned
  exact ⟨⟨rep.plan,Hs⟩,Htime,rep.ticks⟩

theorem k_compiled_fits (copy : Bool) (time : Nat) (ticks : Nat) (out : Payload τ .panel) :
    Finish σ δ (τ:=τ) (.compiled copy time ticks) out := by
  intro ctx
  obtain ⟨Htime,Hticks⟩ : time ≤ σ.cap ∧ ticks ≤ σ.cap := ctx.args
  have rep : PairFit (2*σ.cap) (δ+1) out.value ∧ out.bill ≤ σ.cap := ctx.reply
  have words : out.bill + (time+2*ticks) + 2 ≤ σ.cap := ctx.words
  rw [resume]
  unfold k_compiled
  dsimp only
  split <;> exact ⟨rep.1,by regnum⟩

theorem k_compile_fits (h : Heap τ) (s : Sources τ) (copy : Bool) (out : Payload τ .batch) :
    Finish σ δ (τ:=τ) (.compile h s copy) out := by
  intro ctx
  have Hs : SourceFit (2*σ.cap) (δ+1) s := ctx.args
  have rep : BatchFit σ.cap (δ+1) out := ctx.reply
  rw [resume]
  unfold k_compile
  exact ⟨Hs,rep⟩

end Registers
end Engine
end Interval.Live
