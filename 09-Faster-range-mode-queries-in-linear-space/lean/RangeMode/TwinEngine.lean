module

public import RangeMode.TwinReserve

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

open Thinner (better better_ok)
namespace Grid

def size (s : Grid) (P : Prefixes) := Dense.words s.a+s.extra P
def writeEngine (s : Grid) (P : Prefixes) :=
  append (Dense.words s.a) (Dense.image s.a P) (s.backupWrite P)

def trial (s : Grid) (P : Prefixes) (m b c : Mem) (i j : Nat) : Work Nat :=
  let v := s.check (view m (Dense.words s.a)) i j
  Work.charge (128+v.time) (
    match v.val with
    | some k => ⟨k,4⟩
    | none => better (score P i j) (Dense.query s.a P m i j) (s.evaluate P b c i j))

def time (s : Grid) := 6464+Dense.time s.a+487000000*s.B

theorem trial_ok {s : Grid} (hsize : s.balanced) {P : Prefixes} {m b c : Mem} {i j : Nat} {S : Mask}
    (hp : s.a.b.Monotone P) (hij : i ≤ j) (hj : j < s.a.b.Q)
    (hs : s.s.Small S) (hm : Agrees (size s P) m (writeEngine s P))
    (hb : Agrees s.fixed b (s.filters P)) (hc : Agrees s.s.listSize c (s.s.codes S)) :
    let v := trial s P m b c i j
    v.time ≤ time s ∧
    ∀ k < s.U, (S k ∨ k < s.D) → s.a.b.good P i j k →
      Gate.Plan.Top P s.a.b.p.D i j k → score P i j k ≤ score P i j v.val := by
  have hi := Nat.lt_of_le_of_lt hij hj
  have ht := s.check_time (view m (Dense.words s.a)) i j
  have hv := check_ok (right_part hm) hi hj
  cases he : (s.check (view m (Dense.words s.a)) i j).val with
  | some k =>
    simp only [he] at hv
    simp only [trial,he,Work.charge,time]
    exact ⟨by omega,fun _ hk _ _ _ => hv _ (Nat.lt_of_lt_of_le hk (Nat.le_refl _))⟩
  | none =>
    simp only [he] at hv
    obtain ⟨h₁,h₂⟩ := evaluate_ok hsize hp hij hj hv hs hb hc
    let f := score P i j
    have hh := better_ok f (Dense.query s.a P m i j) (s.evaluate P b c i j)
    refine ⟨?_,?_⟩
    · have := Dense.query_time s.a P m i j
      simp only [trial,he,Work.charge,time,better]; omega
    · intro k hk hu hg htop
      have hd := Nat.lt_of_lt_of_le hk (Nat.le_refl _)
      simp only [trial,he,Work.charge]
      cases hy : s.a.free P (s.a.b.anchor i) k with
      | true =>
        exact Nat.le_trans (h₂ _ hk hu hg hy (Ref.Core.top_edge hp hd hij hg htop)) hh.2
      | false => exact Nat.le_trans (Dense.query_ok (left_part hm) hp hi hj hd hg hy) hh.1


def engine (p : Grid) (hsize : p.balanced) : Engine p.s :=
  ⟨p.D,p.contained,p.fixed,p.filters,p.size,p.writeEngine,
    p.trial,p.time,p.trial_ok hsize⟩

end Grid

end RangeMode.Twin
