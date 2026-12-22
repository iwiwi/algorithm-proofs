module

public import RangeMode.SweepVote

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

structure Level (q : Common) where
  p : Ladder.Span
  eqB : p.B = q.B
  eqQ : p.Q = q.Q
  eqU : p.u = q.s.w
  guard : q.Q*q.B ≤ q.engine.d*p.z.F

namespace Level
variable {q : Common}

def F (z : Level q) := z.p.z.F

def select (z : Level q) (P : Prefixes) (g : Nat) : Mask :=
  fun k => decide (0 < score P (g*z.p.u) ((g+1)*z.p.u) k)

theorem small (z : Level q) (A : List Nat) (g : Nat) : q.s.Small (z.select (q.P A) g) := by
  have hv := Base.votes (p := q.p) (U := q.s.U) (Nat.le_refl _) A
    (Nat.mul_le_mul_right z.p.u (Nat.le_succ g))
  rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hv
  unfold Screen.Small
  unfold select
  rw [Nat.succ_mul]
  apply Nat.le_trans hv
  rw [z.eqU,Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by decide)

def listSize (z : Level q) := z.p.z.q*q.s.listSize
def words (z : Level q) := z.p.z.lc+z.listSize
def write (z : Level q) (A : List Nat) :=
  append z.p.z.lc (z.p.z.table A)
    (pack q.s.listSize fun g => q.s.codes (z.select (q.P A) g))

def codes (z : Level q) (m : Mem) (u : Nat) := view (view m z.p.z.lc) (u/z.p.u*q.s.listSize)
def vote (z : Level q) (P : Prefixes) (K : Keys) (m d : Mem) (i j u : Nat) :=
  q.vote P K m (z.codes d u) i j

structure Wins (z : Level q) (A : List Nat) (i j u : Nat) (v : Work Best) : Prop where
  time : v.time ≤ q.time
  fits : Fits (Ladder.mass A q.B i j) v.val
  big : z.F ≤ high A q.B i j → high A q.B i j ≤ v.val.freq
  exact : A.length < q.s.U*high A q.B i j →
    ∀ x, Ladder.mass A q.B i j x = high A q.B i j →
    0 < z.p.block A x u → high A q.B i j ≤ v.val.freq

theorem vote_ok {z : Level q} {A : List Nat} {i j u : Nat} {m d : Mem}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q) (hu : u < q.Q)
    (hm : Agrees (q.words A) m (q.write A)) (hd : Agrees z.words d (z.write A)) :
    z.Wins A i j u (z.vote (q.P A) (q.p.key A) m d i j u) := by
  have hx : u/z.p.u < z.p.z.q := Ladder.Span.covers (by rw [z.eqQ]; exact hu)
  have he := Common.vote_ok hn hij hj (z.small A (u/z.p.u)) hm (pack_at (right_part hd) hx)
  refine ⟨he.time,he.fits,?_,?_⟩
  · intro hf
    have hh := Nat.lt_of_lt_of_le hn (Nat.le_trans z.guard (Nat.mul_le_mul_left _ hf))
    exact he.exact _ q.engine.within hh (topKey A (i*q.B) (j*q.B)) rfl (fun _ hk _ => Or.inr hk)
  · intro h x hf hs
    apply he.exact _ (Nat.le_refl _) h x hf
    intro k _ hk
    left
    rw [select,decide_eq_true_eq,hk _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _))]
    rw [← z.eqB]; exact hs

end Level

end RangeMode.Sweep
