module

public import RangeMode.SweepCommon

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Common

/-- Rescale all score charges for the four-tier prefix directory. -/
def vote (q : Common) (P : Prefixes) (K : Keys) (m c : Mem) (i j : Nat) : Work Best :=
  let v := q.p.run P m i j (q.choose P m c i j)
  ⟨⟨K v.val,score P i j v.val⟩,8*(1024+v.time)⟩

def time (q : Common) := 8*(1024+q.charge+5120*q.B)

structure Wins (q : Common) (A : List Nat) (S : Mask) (i j : Nat)
    (v : Work Best) : Prop where
  time : v.time ≤ q.time
  fits : Fits (Ladder.mass A q.B i j) v.val
  exact : ∀ D ≤ q.s.U, A.length < D*high A q.B i j →
    ∀ x, Ladder.mass A q.B i j x = high A q.B i j →
    (∀ k < D, (∀ a b, a ≤ b → score (q.P A) a b k = Ladder.mass A q.B a b x) →
       S k ∨ k < q.engine.d) →
    high A q.B i j ≤ v.val.freq

theorem vote_ok {q : Common} {A : List Nat} {m c : Mem} {i j : Nat} {S : Mask}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hs : q.s.Small S) (hm : Agrees (q.words A) m (q.write A))
    (hc : Agrees q.s.listSize c (q.s.codes S)) :
    q.Wins A S i j (q.vote (q.P A) (q.p.key A) m c i j) := by
  obtain ⟨ht,hx,hy⟩ := chosen hn hij hj hs hm hc
  obtain ⟨hr,_,hh⟩ := Base.run_spec (p := q.p) (A := A) (left_part (left_part hm)) hij hj hx
  refine ⟨?_,q.p.fits A hij _,?_⟩
  · change 8*(1024+(q.p.run (q.p.matrix A) m i j (q.choose (q.P A) m c i j)).time) ≤ _
    rw [hr]; change _ ≤ 8*(1024+q.charge+5120*q.p.B); omega
  · intro D hl hd x hf he
    obtain ⟨k,hk,he',hv,hu⟩ := Base.chosen (p := q.p) hij hf hl hd
    apply Nat.le_trans (Nat.le_of_eq hv.symm)
    have hx' := Nat.lt_of_lt_of_le hk hl
    apply hh _ hx'
    exact fun hg => hy k hx' (he _ hk he') hg (fun _ hi =>
      hu _ (Nat.lt_of_lt_of_le hi q.dq))

end Common

end RangeMode.Sweep
