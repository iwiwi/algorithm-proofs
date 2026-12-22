module

public import RangeMode.ThinnerCommon

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

open SparsePass

namespace Common

def vote (q : Common) (s : Band) (P : Prefixes) (K : Keys) (m b c : Mem) (i j : Nat) : Work Best :=
  let v := q.p.run P m i j (q.choose s P m b c i j)
  ⟨⟨K v.val,score P i j v.val⟩,1024+v.time⟩

def time (q : Common) := 1024+q.charge+5120*q.B

structure Wins (q : Common) (s : Band) (A : List Nat) (S : Mask) (i j : Nat)
    (v : Work Best) : Prop where
  time : v.time ≤ q.time
  fits : Fits (Ladder.mass A q.B i j) v.val
  exact : A.length < s.U*high A q.B i j →
    ∀ x, Ladder.mass A q.B i j x = high A q.B i j →
    (∀ k < s.U, (∀ a b, a ≤ b → score (q.P A) a b k = Ladder.mass A q.B a b x) → S k) →
    high A q.B i j ≤ v.val.freq

theorem vote_ok {q : Common} {s : Band} {A : List Nat} {m b c : Mem}
    {i j : Nat} {S : Mask} (h : q.Matches s)
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hs : s.Small S) (hm : Agrees (q.words A) m (q.write A))
    (hb : Agrees s.words b (s.write (q.P A))) (hc : Agrees s.listSize c (s.codes S)) :
    q.Wins s A S i j (q.vote s (q.P A) (q.p.key A) m b c i j) := by
  obtain ⟨ht,hx,hy⟩ := chosen h hn hij hj hs hm hb hc
  obtain ⟨hr,_,hh⟩ := Base.run_spec (p := q.p) (A := A) (left_part hm) hij hj hx
  refine ⟨?_,q.p.fits A hij _,?_⟩
  · dsimp only [vote,time]
    change 1024+(q.p.run (q.p.matrix A) m i j (q.choose s (q.P A) m b c i j)).time ≤ _
    rw [hr]; change _ ≤ 1024+q.charge+5120*q.p.B; omega
  · intro hd x hf he
    have hl : s.U ≤ q.p.d := by
      have hl := s.Ul; rw [h.a] at hl; exact hl
    obtain ⟨k,hk,he',hv,hu⟩ := Base.chosen (p := q.p) hij hf hl hd
    apply Nat.le_trans (Nat.le_of_eq hv.symm)
    apply hh _ (Nat.lt_of_lt_of_le hk hl)
    exact fun hg => hy k hk (he _ hk he') hg (fun _ hi =>
      hu _ (Nat.lt_of_lt_of_le hi q.dq))

end Common

end RangeMode.Thinner
