module

public import RangeMode.ThinnerVote

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

open SparsePass

structure Level (q : Common) where
  s : Band
  p : Ladder.Span
  whole : Bool
  same : q.Matches s
  eqB : p.B = q.B
  eqQ : p.Q = q.Q
  low : p.u*q.B*zeta s.l ≤ 8*s.D
  full : whole = true → s.U*zeta s.l ≤ 8*s.D

namespace Level

variable {q : Common}

def F (z : Level q) := z.p.z.F
def U (z : Level q) := z.s.U

def select (z : Level q) (P : Prefixes) (g : Nat) : Mask :=
  fun k => z.whole || decide (0 < score P (g*z.p.u) ((g+1)*z.p.u) k)

theorem small (z : Level q) (A : List Nat) (g : Nat) : z.s.Small (z.select (q.P A) g) := by
  unfold Band.Small
  cases h : z.whole with
  | true =>
    apply Nat.le_trans _ (z.full h)
    exact Nat.mul_le_mul_right _ (Subset.weight_bound ..)
  | false =>
    have hu : z.s.U ≤ q.p.d := by
      have hs := z.s.Ul; rw [z.same.a] at hs; exact hs
    have hv := Base.votes (p := q.p) hu A (Nat.mul_le_mul_right z.p.u (Nat.le_succ g))
    rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hv
    apply Nat.le_trans _ z.low
    apply Nat.mul_le_mul_right
    unfold select
    simp only [h,Bool.false_or,Nat.succ_mul]; exact hv

def listSize (z : Level q) := z.p.z.q*z.s.listSize
def words (z : Level q) := z.p.z.lc+(z.s.words+z.listSize)
def write (z : Level q) (A : List Nat) :=
  append z.p.z.lc (z.p.z.table A)
    (append z.s.words (z.s.write (q.P A))
      (pack z.s.listSize fun g => z.s.codes (z.select (q.P A) g)))

def data (z : Level q) (m : Mem) := view m z.p.z.lc
def codes (z : Level q) (m : Mem) (u : Nat) :=
  view (view (z.data m) z.s.words) (u/z.p.u*z.s.listSize)
def vote (z : Level q) (P : Prefixes) (K : Keys) (m d : Mem) (i j u : Nat) :=
  q.vote z.s P K m (z.data d) (z.codes d u) i j

structure Wins (z : Level q) (A : List Nat) (i j u : Nat) (v : Work Best) : Prop where
  time : v.time ≤ q.time
  fits : Fits (Ladder.mass A q.B i j) v.val
  exact : A.length < z.U*high A q.B i j →
    ∀ x, Ladder.mass A q.B i j x = high A q.B i j →
    z.whole = true ∨ 0 < z.p.block A x u → high A q.B i j ≤ v.val.freq

theorem vote_ok {z : Level q} {A : List Nat} {i j u : Nat} {m d : Mem}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q) (hu : u < q.Q)
    (hm : Agrees (q.words A) m (q.write A)) (hd : Agrees z.words d (z.write A)) :
    z.Wins A i j u (z.vote (q.P A) (q.p.key A) m d i j u) := by
  have hx : u/z.p.u < z.p.z.q := Ladder.Span.covers (by rw [z.eqQ]; exact hu)
  have he := Common.vote_ok z.same hn hij hj (z.small A (u/z.p.u)) hm (left_part (right_part hd))
    (pack_at (right_part (right_part hd)) hx)
  refine ⟨he.time,he.fits,?_⟩
  intro h x hf hs
  apply he.exact h x hf
  intro k _ hk
  rw [select,Bool.or_eq_true]
  exact hs.imp_right fun hp => by
    rw [decide_eq_true_eq,hk _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _))]
    rw [← z.eqB]; exact hp

end Level

end RangeMode.Thinner
