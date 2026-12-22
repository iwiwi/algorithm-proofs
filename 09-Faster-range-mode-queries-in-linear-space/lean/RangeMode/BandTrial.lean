module

public import RangeMode.BandPatches

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

open Thinner (better better_ok)

def trial (z : Strip q) (P : Prefixes) (m b : Mem) (left : Bool) (i j : Nat) : Work Nat :=
  let v := z.grid.check (view m (Dense.words q.a)) i j
  Work.charge (128+v.time) (
    match v.val with
    | some k => ⟨k,4⟩
    | none => better (score P i j) (Dense.query q.a P m i j) (z.evaluate P b left i j))

def budget (q : Common) := 6464+Dense.time q.a+682000000000*q.B

theorem trial_ok {A : List Nat} {m b : Mem} {i j : Nat}
    (hp : q.a.b.Monotone (q.P A)) (hij : i ≤ j) (hj : j < q.Q)
    (hm : Agrees (z.grid.size (q.P A)) m (z.grid.writeEngine (q.P A)))
    (hb : Agrees z.fixed b (z.filters (q.P A))) (left : Bool) :
    let P := q.P A
    let v := z.trial P m b left i j
    v.time ≤ budget q ∧
    ∀ k < z.D, z.select P (block left i j/z.p.u) k → q.a.b.good P i j k →
      Gate.Plan.Top P q.a.b.p.D i j k → score P i j k ≤ score P i j v.val := by
  have hi := Nat.lt_of_le_of_lt hij hj
  have ht := z.grid.check_time (view m (Dense.words q.a)) i j
  have hv := Twin.Grid.check_ok (s := z.grid) (right_part hm) hi hj
  rw [show z.grid.a=q.a from rfl] at hv
  cases he : (z.grid.check (view m (Dense.words q.a)) i j).val with
  | some k =>
    simp only [he] at hv
    simp only [trial,he,Work.charge,budget]
    exact ⟨by omega,fun _ hk _ _ _ => hv _ (Nat.lt_of_lt_of_le hk z.zone)⟩
  | none =>
    simp only [he] at hv
    obtain ⟨h₁,h₂⟩ := evaluate_ok hp hij hj hv hb left
    let f := score (q.P A) i j
    have hh := better_ok f (Dense.query q.a (q.P A) m i j) (z.evaluate (q.P A) b left i j)
    refine ⟨?_,?_⟩
    · have := Dense.query_time q.a (q.P A) m i j
      simp only [trial,he,Work.charge,budget,better]; omega
    · intro k hk hu hg htop
      have hd := Nat.lt_of_lt_of_le hk z.zone
      simp only [trial,he,Work.charge]
      cases hy : q.a.free (q.P A) (q.a.b.anchor i) k with
      | true =>
        exact Nat.le_trans (h₂ _ hk hu hg hy (Ref.Core.top_edge hp hd hij hg htop)) hh.2
      | false => exact Nat.le_trans (Dense.query_ok (left_part hm) hp hi hj hd hg hy) hh.1

end Strip

end RangeMode.Band
