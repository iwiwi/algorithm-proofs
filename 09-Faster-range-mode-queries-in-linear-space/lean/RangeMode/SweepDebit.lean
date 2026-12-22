module

public import RangeMode.SweepSampler

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Pool

def cost (p : Pool) (a g : Nat) := (p.test (p.step a) g).debit a
def extra (p : Pool) (x : State) (g b : Nat) :=
  p.skip x g && (p.test x g).nice b

theorem pay (p : Pool) (a g : Nat) :
    p.cost (a+1) g ≤ p.cost a g + (a+5)^2 * weight p.G (p.extra (p.step a) g) := by
  let x := p.step a
  let u := p.test x g
  have ha : p.cost a g = u.debit a := rfl
  have hb : p.cost (a+1) g = (p.test (p.update x) g).debit (a+1) := rfl
  rw [ha,hb]
  cases hf : u.fine a with
  | false =>
    have hm : u.debit a = u.e := by rw [Test.debit,ite_eq_right (by simp [hf])]
    rw [hm]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    rw [Test.debit]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  | true =>
    cases hh : p.skip x g with
    | false =>
      have hn : u.nice ((p.graph x).ref (p.choose x g)) = true := by
        rw [choose,ite_eq_right (by simp [hh])]
        exact (Ref.Graph.assignment hh).2
      have he : p.test (p.update x) g =
          { u with live := u.afterKey ((p.graph x).ref (p.choose x g)) } := by
        simp [test,update,hh,u]
      rw [he,Test.debit,ite_eq_left (Test.next hf hn)]
      exact Nat.zero_le _
    | true =>
      have he : p.test (p.update x) g = u := by simp [test,update,hh,u]
      have he' : p.extra (p.step a) g = u.nice := by
        funext b
        change (p.skip x g && u.nice b) = _
        rw [hh]; rfl
      rw [he,Test.debit,he']
      split
      · exact Nat.zero_le _
      · rename_i h
        have hx : 4*u.T < (a+5)*u.m := Nat.lt_of_not_ge
          fun hg => h (decide_eq_true hg)
        exact Nat.le_trans (Test.many hx) (Nat.le_add_left _ _)

theorem sum_extra (p : Pool) (x : State) :
    p.P * total p.G (fun g => weight p.G (p.extra x g)) ≤ p.G^2 := by
  unfold weight
  rw [total_flip,← total_scale,Nat.pow_two]
  apply total_bound
  intro b hb
  have hv := Nat.le_of_add_left_le ((p.graph x).sparse p.P b hb)
  have hh : (p.graph x).hits ((p.graph x).free p.P) b =
      total p.G (fun g => bit (p.extra x g b)) := by
    unfold Ref.Graph.hits
    apply total_congr
    intro g _
    change total 1 (fun i => bit (_ && _)) = _
    rw [total,total,Nat.zero_add]
    rfl
  rw [hh,show (p.graph x).d = 1 from rfl,Nat.mul_one] at hv
  exact hv

theorem sum_cost (p : Pool) (s : Nat) :
    p.P * total p.G (p.cost s) ≤ s*((s+4)^2*p.G^2) := by
  induction s with
  | zero =>
    have he (g : Nat) (_ : g < p.G) : p.cost 0 g = 0 := by
      rw [cost,Test.debit,ite_eq_left]
      apply decide_eq_true
      exact Nat.mul_le_mul_left _ (Test.max_m _)
    simp [total_congr he,total_const]
  | succ s ih =>
    have hx := total_le (n := p.G) (fun g _ => p.pay s g)
    rw [total_add,total_scale] at hx
    apply Nat.le_trans (Nat.mul_le_mul_left p.P hx)
    rw [Nat.mul_add,Nat.mul_left_comm p.P ((s+5)^2),Nat.succ_mul]
    apply Nat.add_le_add
    · apply Nat.le_trans ih
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    · exact Nat.mul_le_mul_left _ (p.sum_extra _)

end Pool

end RangeMode.Sweep
