module

public import Fast.Simulation

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

variable {a : Inv.Scale} {n i k x : ℕ} {m v : Heap} {b : Bank}

def Image (l : ℕ) (m v : Heap) : Prop := ∀ b i, i < l → v b (i+reserve b)=m b i

theorem Image.key {l : ℕ} (h : Image l m v) (k : ℕ) : Image l m (wr v 10 0 k) := by
  intro b i hi
  by_cases e : b=10
  · subst b
    rw [wr_self,put_ne (by simp [reserve])]
    exact h _ _ hi
  rw [wr_other e]
  exact h _ _ hi

theorem start_agrees (l : ℕ) (xs : List ℕ) : Image l (start xs) (start xs) := by
  intro b i _
  by_cases e : b=10
  · subst b; simp +decide [start]
  simp [reserve,e]

theorem old_cell (h : x < a.s) : x < cells a := by unfold cells; omega
theorem zero_cell (a : Inv.Scale) : 0 < cells a := by
  apply old_cell
  have := bp a
  rwa [B_eq] at this

/-- Execute the length finder in the wider machine. The sole changed cell
is the one reserved by the translation of reads and writes in bank ten. -/
theorem find_reserved {xs : List ℕ} (ha : a=scale xs.length) (l s : ℕ) (hp : 0 < s) :
    ∃ v, Run (wide a) s findK (init xs.length) (start xs) v (40*a.N) ∧
      Image l (start xs) v ∧ v 10 0=a.K := by
  have one : ∀ {r : Tape} {u : Heap}, Eval (wide a) s r u 1 1 :=
    .lit (grows a (a.small (show 1 ≤ a.N from a.npos)))
  let n := xs.length
  let t := init n
  let m := start xs
  let P := fun i v => Image l m v ∧ v 10 0=min (i+1) a.K
  have hk : a.K=n.log2+1 := by rw [ha]; rfl
  have hn : n < a.N := by rw [ha]; exact Inv.Scale.nlt n
  have h0 : P 0 (wr m 10 0 1) :=
    ⟨(start_agrees _ _).key _,by rw [wr_self,put_eq,Nat.min_eq_left a.pos]⟩
  have en : Eval (wide a) s t (wr m 10 0 1) (.reg 0) n := .regEq rfl (grows a (a.small hn.le))
  have step : ∀ i, i < n → ∀ v, P i v → ∃ z,
      Run (wide a) s (.branch (less (.reg 0) (pow2 scratch))
        .skip (.store 10 0 (scratch+1))) (put t 7 i) v z 26 ∧ P (i+1) z := by
    intro i _ v hv
    let j := min (i+1) a.K
    have hl : j ≤ a.K := min_le_right _ _
    have h1 : 1 ≤ j := le_min (Nat.succ_pos _) a.pos
    have ek : Eval (wide a) s (put t 7 i) v scratch j :=
      Eval.zero.load hp hv.2 (grows a (a.small (hl.trans a.kn.le)))
    have et := ek.pow ((a.shift hl).trans_le (wwide a))
    have e : Eval (wide a) s (put t 7 i) v (.reg 0) n := .regEq (by rfl) en.word
    have iff : j < a.K ↔ 2^j ≤ n := by
      by_cases h : n=0
      · rw [h,Nat.log2_zero] at hk
        have : 0 < 2^j := Nat.pow_pos (by decide)
        omega
      rw [hk,← Nat.le_log2 h]
      omega
    by_cases hj : j < a.K
    · have hc : j+1 ≤ a.N := hj.trans_le a.kn.le
      have es := ek.add one (grows a (a.small hc))
      refine ⟨_,(Run.no (e.ge et (iff.mp hj)) (.store .zero hp es)).more
        (by decide),hv.1.key _,?_⟩
      rw [wr_self,put_eq]
      unfold j at *
      omega
    refine ⟨v,(Run.yes (e.lt et (by omega)) (by decide) .skip).more (by decide),hv.1,?_⟩
    rw [hv.2]
    unfold j at *
    omega
  obtain ⟨v,hv,iv,kv⟩ := Run.loopState (i:=7) (t:=3+28*n) P 26 en h0 step
    (by change 1+2+2*n+n*26 ≤ _; omega)
  have e : a.K ≤ n+1 := by have := Nat.log2_le_self n; omega
  rw [min_eq_right e] at kv
  refine ⟨v,((Run.store .zero hp one).seq hv).more ?_,iv,kv⟩
  change 3+(3+28*n)+1 ≤ _
  omega

theorem wide_find {xs : List ℕ} (ha : a=scale xs.length) :
    ∃ v, Run (wide a) (cells a) findK (init xs.length) (start xs) v (40*a.N) ∧
      Agrees a (start xs) v ∧ v 10 0=a.K :=
  find_reserved ha a.s (cells a) (zero_cell a)

end Fast.Arith
