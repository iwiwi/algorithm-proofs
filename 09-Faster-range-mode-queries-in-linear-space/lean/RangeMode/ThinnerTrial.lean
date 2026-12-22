module

public import RangeMode.SparsePassSpace

@[expose] public section

namespace RangeMode.Thinner
open Probe Packed Thin Digits Deep Fringe Ladder

open SparsePass

def better (f : Vec) (x y : Work Nat) : Work Nat :=
  ⟨if f x.val < f y.val then y.val else x.val,2048+x.time+y.time⟩

theorem better_ok (f : Vec) (x y : Work Nat) :
    f x.val ≤ f (better f x y).val ∧ f y.val ≤ f (better f x y).val := by
  unfold better; split <;> dsimp only <;> omega

namespace Trial

def size (s : Band) (P : Prefixes) := Dense.words s.a+s.a.space P s.B
def write (s : Band) (P : Prefixes) :=
  append (Dense.words s.a) (Dense.image s.a P) (s.a.write P s.B)

def query (s : Band) (P : Prefixes) (m b c : Mem) (i j : Nat) : Work Nat :=
  let v := s.a.check (view m (Dense.words s.a)) i j
  Work.charge (128+v.time) (
    match v.val with
    | some k => ⟨k,4⟩
    | none => better (score P i j) (Dense.query s.a P m i j) (s.query P b c i j))

def time (s : Band) := 2240+Dense.time s.a+1700000*s.B

theorem query_ok {s : Band} {P : Prefixes} {m b c : Mem} {i j : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hij : i ≤ j) (hj : j < s.a.b.Q)
    (hs : s.Small S) (hm : Agrees (size s P) m (write s P))
    (hb : Agrees s.words b (s.write P)) (hc : Agrees s.listSize c (s.codes S)) :
    let v := query s P m b c i j
    v.time ≤ time s ∧
    ∀ k < s.U, S k → s.a.b.good P i j k →
      Gate.Plan.Top P s.a.b.p.D i j k → score P i j k ≤ score P i j v.val := by
  have hi := Nat.lt_of_le_of_lt hij hj
  have ht := s.a.check_time (view m (Dense.words s.a)) i j
  have hv := Ref.Core.check_ok (right_part hm) hi hj
  cases he : (s.a.check (view m (Dense.words s.a)) i j).val with
  | some k =>
    simp only [he] at hv
    simp only [query,he,Work.charge,time]
    exact ⟨by omega,fun _ hk _ _ _ => hv _ (Nat.lt_of_lt_of_le hk s.Ul)⟩
  | none =>
    simp only [he] at hv
    obtain ⟨h₁,h₂⟩ := Band.query_ok hp hi hj hv hs hb hc
    let f := score P i j
    have hh := better_ok f (Dense.query s.a P m i j) (s.query P b c i j)
    refine ⟨?_,?_⟩
    · have := Dense.query_time s.a P m i j
      simp only [query,he,Work.charge,time,better]; omega
    · intro k hk hu hg htop
      have hd := Nat.lt_of_lt_of_le hk s.Ul
      simp only [query,he,Work.charge]
      cases hy : s.a.free P (s.a.b.anchor i) k with
      | true =>
        exact Nat.le_trans (h₂ _ hk hu hy (Ref.Core.top_edge hp hd hij hg htop)) hh.2
      | false => exact Nat.le_trans (Dense.query_ok (left_part hm) hp hi hj hd hg hy) hh.1

end Trial

end RangeMode.Thinner
