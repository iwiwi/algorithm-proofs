module

public import RangeMode.AgRetained

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Count down a fixed exponent by unit shifts, using two registers
outside the input tuple. No large literal needs to fit the data word. -/
def shifts : Nat → Block
  | 0 => Block.skip
  | k+1 => (shifts k).seq (Block.bin 4 .shr 4 5)

def testLength (K : Nat) := ((Block.mov 4 0).seq (Block.lit 5 1)).seq (shifts K)
def undo := (Block.lit 4 0).seq (Block.lit 5 0)
def bySize (K : Nat) (big small : Block) :=
  (testLength K).seq (Block.branch 5 4 (undo.seq big) (undo.seq small))
def shiftRegs (r : Tape) (K : Nat) : Tape := put (put r 5 1) 4 (r 0/2^K)

variable {a : Arena} {m r u v : Tape} {K t : Nat} {big small : Block}

theorem shifting (h : Small a.w r) (K : Nat) :
    Goes a (shifts K) (shiftRegs r 0) m (shiftRegs r K) m K := by
  induction K with
  | zero => exact Goes.skip
  | succ k ih =>
    have hr : Op.apply .shr a.w (shiftRegs r k 4) (shiftRegs r k 5) = r 0/2^(k+1) := by
      simp only [shiftRegs,put,show (5:Nat)≠4 by decide,ite_false,ite_true]
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
      exact Bin.sound (a:=.shift) (M:=2^a.w)
        ⟨fun g => False.elim (g rfl),fun g => by cases g⟩ (Nat.le_refl _)
        (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (h _))
    have he : put (shiftRegs r k) 4 (r 0/2^(k+1))=shiftRegs r (k+1) := by
      funext j; unfold shiftRegs put; split <;> rfl
    rw [shifts,←he]
    exact ih.seq (Goes.bin_eq _ _ _ _ hr)

theorem test_length (h : Small a.w r) (hw : 1<2^a.w) :
    Goes a (testLength K) r m (shiftRegs r K) m (2+K) := by
  have he : put (put r 4 (r 0)) 5 1=shiftRegs r 0 := by
    funext j; simp only [shiftRegs,put,Nat.pow_zero,Nat.div_one]
    split <;> split <;> first | rfl | omega
  have hg := (Goes.mov (a:=a) (m:=m) (r:=r) 4 0).seq (Goes.lit 5 hw)
  rw [he] at hg
  exact hg.seq (shifting h K)

theorem undo_test (h4 : r 4=0) (h5 : r 5=0) :
    Goes a undo (shiftRegs r K) m r m 2 := by
  have he : put (put (shiftRegs r K) 4 0) 5 0=r := by
    funext j; simp only [shiftRegs,put]
    split
    · subst j; exact h5.symm
    split
    · subst j; exact h4.symm
    rfl
  have hv : 0<2^a.w := Nat.pow_pos (by decide)
  have hg := (Goes.lit (a:=a) (m:=m) (r:=shiftRegs r K) 4 hv).seq (Goes.lit 5 hv)
  rw [he] at hg
  exact hg

theorem Goes.above (h : Goes a big r m u v t)
    (hv : Small a.w r) (hw : 1<2^a.w) (h4 : r 4=0) (h5 : r 5=0)
    (hs : 2^K≤r 0) (small : Block) :
    Goes a (bySize K big small) r m u v (K+6+t) := by
  have hh : shiftRegs r K 5 ≤ shiftRegs r K 4 := by
    simp only [shiftRegs,put,show (5:Nat)≠4 by decide,ite_false,ite_true]
    exact Nat.div_pos hs (Nat.pow_pos (by decide))
  exact ((test_length hv hw).seq (Goes.yes hh ((undo_test h4 h5).seq h))).le (by omega)

theorem Goes.below (h : Goes a small r m u v t)
    (hv : Small a.w r) (hw : 1<2^a.w) (h4 : r 4=0) (h5 : r 5=0)
    (hs : r 0<2^K) (big : Block) :
    Goes a (bySize K big small) r m u v (K+6+t) := by
  have hh : shiftRegs r K 4 < shiftRegs r K 5 := by
    simp [shiftRegs,put,Nat.div_eq_of_lt hs]
  exact ((test_length hv hw).seq (Goes.no hh ((undo_test h4 h5).seq h))).le (by omega)

def cutPower := Cross.Wide.cutoffW Bulk.standard 1-1

theorem threshold_iff {n : Nat} (hn : 0<n) (k : Nat) :
    k≤n.log2+1 ↔ 2^(k-1)≤n := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show k-1≤n.log2 by omega)) (Nat.log2_self_le (Nat.ne_of_gt hn))
  intro h
  have he := Nat.lt_of_le_of_lt h (Nat.lt_log2_self (n:=n))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp he
  omega

theorem threshold_exists (k : Nat) :
    ∃ K : Nat, ∀ n, 0<n → (k≤n.log2+1 ↔ 2^K≤n) :=
  ⟨k-1,fun _ hn => threshold_iff hn k⟩

theorem above_cutoff : ∃ K : Nat, ∀ n, 0<n → (Above n ↔ 2^K≤n) :=
  threshold_exists (Cross.Wide.cutoffW Bulk.standard 1)

end RangeMode.AG
