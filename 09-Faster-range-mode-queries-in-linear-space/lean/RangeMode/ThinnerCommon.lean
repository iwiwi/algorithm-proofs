module

public import RangeMode.ThinnerTrial

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

open SparsePass

/-- Shared data at every level, including when looking up a
subinterval to obtain a witness. -/
structure Common where
  a : Ref.Core
  B : Nat
  bp : 0 < B
  dq : a.b.p.D ≤ a.b.Q
  maxN : a.b.Q*B ≤ 2^a.b.p.l
  wide : 2*a.b.M ≤ a.b.R

namespace Common

def p (q : Common) : Base := ⟨q.a.b,q.B,q.a.b.p.D,q.bp,q.a.dp,q.dq,q.maxN,q.wide⟩

def P (q : Common) (A : List Nat) := q.p.matrix A
def Q (q : Common) := q.a.b.Q

theorem mono {q : Common} {A : List Nat} (hn : A.length < q.Q*q.B) : q.a.b.Monotone (q.P A) := by
  have hh : Jump.MatrixRows q.p.d q.p.b.Q (q.P A) := Base.rows (p := q.p) hn
  exact ⟨q.wide,fun _ _ _ _ h => hh.mono _ _ _ h,fun _ _ _ =>
    Nat.lt_of_le_of_lt (q.p.bounded A _ _) (Nat.lt_of_lt_of_le hn q.maxN)⟩

def menuSize (q : Common) := q.a.b.p.G*q.B
def words (q : Common) (A : List Nat) :=
  q.menuSize+(Dense.words q.a+q.a.space (q.P A) q.B)
def write (q : Common) (A : List Nat) :=
  append q.menuSize (q.p.menus (q.P A))
    (append (Dense.words q.a) (Dense.image q.a (q.P A)) (q.a.write (q.P A) q.B))

structure Matches (q : Common) (s : Band) : Prop where
  a : s.a = q.a
  B : s.B = q.B

def choose (q : Common) (s : Band) (P : Prefixes) (m b c : Mem) (i j : Nat) :=
  let v := Trial.query s P (view m q.menuSize) b c i j
  (⟨if v.val < q.Q then v.val else 0,v.time+32⟩ : Work Nat)

def charge (q : Common) := 2272+Dense.time q.a+1700000*q.B

theorem chosen {q : Common} {s : Band} {A : List Nat} {m b c : Mem}
    {i j : Nat} {S : Mask} (h : q.Matches s)
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hs : s.Small S) (hm : Agrees (q.words A) m (q.write A))
    (hb : Agrees s.words b (s.write (q.P A))) (hc : Agrees s.listSize c (s.codes S)) :
    let v := q.choose s (q.P A) m b c i j
    v.time ≤ q.charge ∧ v.val < q.Q ∧
    ∀ k < s.U, S k → q.a.b.good (q.P A) i j k →
      Gate.Plan.Top (q.P A) q.p.d i j k →
        score (q.P A) i j k ≤ score (q.P A) i j v.val := by
  have hr : Agrees (Trial.size s (q.P A)) (view m q.menuSize) (Trial.write s (q.P A)) := by
    rw [Trial.size,Trial.write,h.a,h.B]; exact right_part hm
  obtain ⟨ht,hv⟩ := Trial.query_ok (by rw [h.a]; exact mono hn) hij
    (by rw [h.a]; exact hj) hs hr hb hc
  rw [Trial.time,h.a,h.B] at ht
  rw [h.a] at hv
  have hp : 0 < q.Q := Nat.lt_of_lt_of_le q.a.dp q.dq
  dsimp only [choose]
  refine ⟨by unfold charge; omega,by split <;> omega,?_⟩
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

end RangeMode.Thinner
