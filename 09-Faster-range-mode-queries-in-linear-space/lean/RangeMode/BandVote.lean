module

public import RangeMode.BandMenu

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Wins (B D H time : Nat) (p : Ladder.Span)
    (A : List Nat) (i j u : Nat) (v : Work Best) : Prop where
  time_le : v.time ≤ time
  fits : Fits (Ladder.mass A B i j) v.val
  large : A.length < H*high A B i j → high A B i j ≤ v.val.freq
  exact : A.length < D*high A B i j →
    ∀ x, Ladder.mass A B i j x = high A B i j →
    0 < p.block A x u → high A B i j ≤ v.val.freq

namespace Strip
variable {q : Common} {z : Strip q}

def vote (z : Strip q) (P : Prefixes) (K : Keys) (m : Mem) (left : Bool) (i j : Nat) : Work Best :=
  let v := q.p.run P m i j (z.read P m left i j)
  ⟨⟨K v.val,score P i j v.val⟩,8*(1024+v.time)⟩

def charge (q : Common) := 8*(1024+(budget q+32)+5120*q.B)

theorem vote_ok {A : List Nat} {m : Mem} {i j : Nat}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hm : Agrees (z.size A) m (z.write A)) (left : Bool) :
    Wins q.B z.D 0 (charge q) z.p A i j (block left i j)
      (z.vote (q.P A) (q.p.key A) m left i j) := by
  obtain ⟨ht,hx,hy⟩ := read_ok hn hij hj hm left
  obtain ⟨hr,_,hh⟩ := Base.run_spec (p := q.p) (A := A) (left_part (left_part hm)) hij hj hx
  refine ⟨?_,q.p.fits A hij _,by simp,?_⟩
  · change 8*(1024+(q.p.run (q.p.matrix A) m i j (z.read (q.P A) m left i j)).time) ≤ _
    rw [hr]; change _ ≤ 8*(1024+(budget q+32)+5120*q.p.B); omega
  · intro hd x hf he
    obtain ⟨k,hk,he',hv,hu⟩ := Base.chosen (p := q.p) hij hf z.zone hd
    apply Nat.le_trans (Nat.le_of_eq hv.symm)
    have hx' := Nat.lt_of_lt_of_le hk z.zone
    apply hh _ hx'
    have hs : z.select (q.P A) (block left i j/z.p.u) k := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true hx',decide_eq_true ?_⟩
      rw [Ladder.Span.block,z.eqB] at he
      exact (he' _ _ (Nat.mul_le_mul_right z.p.u (Nat.le_succ (block left i j/z.p.u)))).symm ▸
        (show 0 < Ladder.mass A q.p.B _ _ x from he)
    exact fun hg => hy k hk hs hg (fun _ hi => hu _ (Nat.lt_of_lt_of_le hi q.dq))

end Strip

end RangeMode.Band
