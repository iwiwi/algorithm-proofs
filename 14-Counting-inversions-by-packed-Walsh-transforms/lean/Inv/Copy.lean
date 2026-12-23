module

public import Inv.Packet

@[expose] public section
namespace Inv.RAM
open E

/-- Copy the parent before any child is allowed to overwrite its cells. -/
def copyCode : Code := .repeat 19 packets (.store 4 (reg 19) (read 3 (reg 17 + reg 19)))

def clearRowCode : Code :=
  .store 3 (reg 17) 0 ▷ .store 3 (reg 18) 0 ▷ .store 1 1 0 ▷ .store 1 2 0

def rowCode : Code := copyCode ▷ clearRowCode ▷ .repeat 19 packets packetCode

variable {q : Scale} {m v u : Heap} {r : Tape} {a t c base k : Nat}
  {xs : List Nat}

structure Copied (q : Scale) (base : Nat) (m : Heap) (k : Nat) (u : Heap) : Prop
    extends Stable q m u where
  acc : u 1 = m 1
  data : u 3 = m 3
  same : ∀ i, i < k → u 4 i = m 3 (base+i)

theorem runCopy (args : RowArgs q a base c r) (ar : Area q base c)
    (hl : xs.length = 2*c) (hp : Digits q.R xs) (hc : Holds q.R q.L (m 3) base xs)
    (ht : Table q m) :
    ∃ u, Run q.w q.s copyCode r m u (18*(2*c/q.L+1)) ∧
      Copied q base m (2*c/q.L+1) u ∧ Holds q.R q.L (u 4) 0 xs := by
  have step : ∀ j, j < 2*c/q.L+1 → ∀ u, Copied q base m j u →
      ∃ v, Run q.w q.s (.store 4 (reg 19) (read 3 (reg 17 + reg 19)))
        (put r 19 j) u v 7 ∧ Copied q base m (j+1) v := by
    intro j hj u hu
    have hk := packetRange hj
    have := Nat.le_mul_of_pos_right j q.lpos
    have := ar.read
    have hi : base+j < q.s := by omega
    have hd : Digits q.R (packet q.L xs j) := (hp.drop _).take _
    have hw := hd.pack_bound q.rpos (packet_le q.L xs j)
    have hv : m 3 (base+j) < 2^q.w := by
      rw [hc j (by omega)]
      exact q.small (Nat.le_trans (Nat.le_of_lt hw) q.dn)
    have ej : Eval q.w q.s (put r 19 j) u (reg 19) j := .regEq put_eq (q.addr (by omega))
    have eb : Eval q.w q.s (put r 19 j) u (reg 17) base :=
      .regEq (by simp +decide [args.left]) (q.addr (by omega))
    have he := (eb.add ej (q.addr hi)).load (b:=3) hi (by rw [hu.data]) hv
    refine ⟨_, (Run.store (b:=4) ej (by omega) he).more (by decide),
      ⟨⟨?_,hu.table.store_kept (by decide)⟩,?_,?_,?_⟩⟩
    · simp +decide [hu.input]
    · simp +decide [hu.acc]
    · simp +decide [hu.data]
    · intro i hi'
      by_cases e : i = j
      · simp [e]
      · simp [e,hu.same i (by omega)]
  have first : Copied q base m 0 m := ⟨⟨rfl,ht⟩,rfl,rfl,by intro i hi; omega⟩
  obtain ⟨u,hu,hf⟩ := Run.loopState (i:=19) (t:=18*(2*c/q.L+1)) (Copied q base m) 7
    (args.countEval ar) first step (by change 5 + 2 + 2*(2*c/q.L+1) + (2*c/q.L+1)*7 ≤ 18*(2*c/q.L+1); generalize 2*c/q.L = y; omega)
  refine ⟨u,hu,hf,hc.move ?_⟩
  intro i hi
  rw [Nat.zero_add]
  exact hf.same i (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le q.lpos).mpr (by omega)))

def cleared (base c : Nat) (m : Heap) :=
  wr (wr (wr (wr m 3 base 0) 3 (base+4*c) 0) 1 1 0) 1 2 0

theorem runClearRow (args : RowArgs q a base c r) (ar : Area q base c) (m : Heap) :
    Run q.w q.s clearRowCode r m (cleared base c m) 20 := by
  have := ar.right
  have hl : base < q.s := by omega
  have hr : base+4*c < q.s := by omega
  refine Run.more (.seq (.store (.regEq args.left (q.addr hl)) hl .zero)
    (.seq (.store (.regEq args.right (q.addr hr)) hr .zero)
      (.seq (.store (.one (q:=q)) (Scale.cell1 q) .zero)
        (.store (.two (q:=q)) (Scale.cell2 q) .zero)))) (by decide)

theorem clear_correct (ar : Area q base c) (h : Copied q base m k u)
    (hc : Holds q.R q.L (u 4) 0 xs) :
    Processed q a base c (m 1 0) m xs 0 (cleared base c u) := by
  have hp := ar.pos
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · simp +decide [cleared,h.input]
  · exact (((h.table.store_kept (by decide)).store_kept (by decide)).store_kept
      (by decide)).store_kept (by decide)
  · intro i hi
    simp +decide [cleared,show i ≠ base by omega,show i ≠ base+4*c by omega,h.data]
  · simp +decide [cleared,hc]
  · simp only [Nat.zero_mul,List.take_zero]
    constructor
    · simp +decide [cleared,h.acc,toll,pairs]
    · simp +decide [cleared,low]
    · simp +decide [cleared,high]
    · apply Holds.empty q.lpos
      simp +decide [cleared]; rw [put_ne (by omega),put_eq]
    · apply Holds.empty q.lpos
      simp +decide [cleared]

theorem runRow (args : RowArgs q a base c r) (ar : Area q base c)
    (ha : a < q.R) (hl : xs.length = 2*c) (hp : Portion q a c xs)
    (hc : Holds q.R q.L (m 3) base xs) (ht : Table q m) (hb : m 1 0 ≤ q.N*q.N) :
    ∃ v, Run q.w q.s rowCode r m v (220*(2*c/q.L+1)) ∧
      Stable q m v ∧ Region m v base (base+8*c) ∧ Splitting q a base c (m 1 0) v xs := by
  obtain ⟨u,hu,hs,he⟩ := runCopy args ar hl hp.digits hc ht
  obtain ⟨v,hv,hf⟩ := runPackets args ar ha hl hp hb (clear_correct ar hs he)
  exact ⟨v,(hu.seq ((runClearRow args ar u).seq hv)).more (by generalize 2*c/q.L = y; omega),hf⟩

end Inv.RAM
