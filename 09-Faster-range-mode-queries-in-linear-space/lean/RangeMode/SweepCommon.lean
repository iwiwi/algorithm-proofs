module

public import RangeMode.SweepTrial

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Interface used by the three calls on a grid. The implementation
owns fixed filter arrays and a separately sized backup area. -/
structure Engine (s : Screen) where
  d : Nat
  within : d ≤ s.U
  fixed : Nat
  filter : Prefixes → Mem
  size : Prefixes → Nat
  write : Prefixes → Mem
  query : Prefixes → Mem → Mem → Mem → Nat → Nat → Work Nat
  time : Nat
  ok : ∀ {P : Prefixes} {m b c : Mem} {i j : Nat} {S : Mask},
    s.a.b.Monotone P → i ≤ j → j < s.a.b.Q →
    s.Small S → Agrees (size P) m (write P) →
    Agrees fixed b (filter P) → Agrees s.listSize c (s.codes S) →
    let v := query P m b c i j
    v.time ≤ time ∧ ∀ k < s.U, (S k ∨ k < d) → s.a.b.good P i j k →
      Gate.Plan.Top P s.a.b.p.D i j k → score P i j k ≤ score P i j v.val

def standard (s : Screen) : Engine s :=
  ⟨s.z.d,s.z.within,s.filterCells,s.filterImage,Trial.size s,Trial.write s,
    Trial.query s,Trial.time s,Trial.query_ok⟩

structure Common where
  s : Screen
  engine : Engine s := standard s
  dq : s.U ≤ s.a.b.Q
  maxN : s.a.b.Q*s.B ≤ 2^s.a.b.p.l
  wide : 2*s.a.b.M ≤ s.a.b.R

namespace Common

def a (q : Common) := q.s.a
def B (q : Common) := q.s.B
def Q (q : Common) := q.a.b.Q
theorem bp (q : Common) : 0 < q.B := q.s.bp
def env (q : Common) : Thinner.Common := ⟨q.a,q.B,q.bp,q.dq,q.maxN,q.wide⟩
def p (q : Common) : Base := q.env.p
def P (q : Common) (A : List Nat) := q.p.matrix A

def menuSize (q : Common) := q.a.b.p.G*q.B
def core (q : Common) := q.menuSize+q.engine.fixed
def words (q : Common) (A : List Nat) := q.core+q.engine.size (q.P A)
def write (q : Common) (A : List Nat) :=
  append q.core
    (append q.menuSize (q.p.menus (q.P A)) (q.engine.filter (q.P A)))
    (q.engine.write (q.P A))

def choose (q : Common) (P : Prefixes) (m c : Mem) (i j : Nat) :=
  let v := q.engine.query P (view m q.core) (view m q.menuSize) c i j
  (⟨if v.val < q.Q then v.val else 0,v.time+32⟩ : Work Nat)

def charge (q : Common) := q.engine.time+32

theorem chosen {q : Common} {A : List Nat} {m c : Mem} {i j : Nat} {S : Mask}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hs : q.s.Small S) (hm : Agrees (q.words A) m (q.write A))
    (hc : Agrees q.s.listSize c (q.s.codes S)) :
    let v := q.choose (q.P A) m c i j
    v.time ≤ q.charge ∧ v.val < q.Q ∧
    ∀ k < q.s.U, (S k ∨ k < q.engine.d) → q.a.b.good (q.P A) i j k →
      Gate.Plan.Top (q.P A) q.p.d i j k →
        score (q.P A) i j k ≤ score (q.P A) i j v.val := by
  obtain ⟨ht,hv⟩ := q.engine.ok (P := q.P A) (Thinner.Common.mono (q := q.env) hn) hij hj hs
    (right_part hm) (right_part (left_part hm)) hc
  have hp : 0 < q.Q := Nat.lt_of_lt_of_le q.a.dp q.dq
  dsimp only [choose]
  refine ⟨Nat.add_le_add_right ht _,by split <;> omega,?_⟩
  intro k hk hs' hg hh
  apply Nat.le_trans (hv _ hk hs' hg hh)
  split
  · exact Nat.le_refl _
  · rename_i he
    have hz := Nat.le_trans q.dq (Nat.le_of_not_gt he)
    have hw := Base.rows (p := q.p) (A := A) hn
    unfold P at hz
    unfold P score
    rw [hw.pad _ _ hz,hw.pad _ _ hz]
    exact Nat.zero_le _

end Common

end RangeMode.Sweep
