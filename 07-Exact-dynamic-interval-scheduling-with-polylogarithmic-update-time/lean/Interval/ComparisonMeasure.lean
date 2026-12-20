module

public import Interval.OuterMeasure

@[expose] public section

namespace Interval.OrderedKeys.Meter

variable {τ : Domain}
open Interval.Fast.Meter (startTicks start_le gatherTicks gather_le clean_of_rep)

def openTicks (p : Params) : (Pool τ.T) → Nat
  | [] => 3 + startTicks (native p) []
  | i :: is =>
    let prev := openPool p is
    1 + openTicks p is + finishTicks p prev.state (.put i)

def resetTicks (p : Params) (s : Core τ) : Nat :=
  let live := (Fast.members s.inner.frames).filterMap (original (bits p) s.slots)
  4 + s.inner.frames.length + gatherTicks s.inner.frames +
    (3+(native p).w)*live.length + openTicks p live

def editTicks (p : Params) (s : State τ) (e : Edit τ.T) : Nat :=
  3 + finishTicks p s.core e +
    if s.age+1 < p.n then 0 else resetTicks p (finishStep p s.core e).state

variable {p : Params} {xs : Pool τ.T} {count cash : Nat} {s : Core τ} {st : State τ} {e : Edit τ.T}

theorem open_le (valid : Valid p.n xs) :
    openTicks p xs+1 ≤ unit p * (openPool p xs).work := by
  induction xs with
  | nil =>
    have a := start_le (native p) []
    simp only [openTicks, openPool, empty, unit, Nat.mul_add (128*((native p).w+1)), Nat.mul_one]
    rw [Nat.mul_assoc 64] at a
    rw [Nat.mul_assoc 128]
    omega
  | cons i is ih =>
    obtain ⟨tail, legal⟩ := valid_tail (p := p) valid
    obtain ⟨_, _, _, inv, _⟩ := openPool_ok (p := p) tail
    have le := valid.2.1
    rw [List.length_cons] at le
    have pay := finish_le inv legal (by omega)
    have := ih tail
    simp only [openTicks, openPool, merge, Nat.mul_add (unit p)]
    omega

theorem gather_pay (d k m : Nat) :
    4+k+(1+2*k+(3*d+1)*m)+(3+d)*m ≤ 128*(d+1)*(1+k+m) := by
  simp only [Nat.add_mul, Nat.succ_mul, Nat.mul_add d, Nat.mul_one]
  omega

theorem reset_le (inv : Holds p count xs s cash) :
    resetTicks p s ≤ unit p * (reset p s).work := by
  let live := (Fast.members s.inner.frames).filterMap (original (bits p) s.slots)
  have pm := inv.recover
  have v := inv.live
  have legal : Valid p.n live := ⟨(pm.symm.map _).nodup v.1,
    pm.length_eq ▸ v.2.1, fun i m => v.2.2 i (pm.subset m)⟩
  obtain ⟨_, inner, _⟩ := inv.ledger
  obtain ⟨_, rep, _⟩ := inner.ledger
  have g := gather_le (clean_of_rep rep)
  have len : live.length = (Fast.members s.inner.frames).length := by
    rw [show live.length = xs.length from pm.length_eq, rep.contents.length_eq, encode_length]
  have bill : 4+s.inner.frames.length+gatherTicks s.inner.frames+
      (3+(native p).w)*live.length ≤ unit p*(1+s.inner.frames.length+live.length) := by
    rw [len]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left g _) _) (gather_pay ..)
  have pay := open_le (p := p) legal
  change 4+s.inner.frames.length+gatherTicks s.inner.frames+
    (3+(native p).w)*live.length+openTicks p live ≤
    unit p*((1+s.inner.frames.length+live.length)+(openPool p live).work)
  rw [Nat.mul_add (unit p)]
  omega

theorem edit_le (h : Outer p xs st cash) (a : Legal p.n xs e) :
    editTicks p st e ≤ unit p*(editOuter p st e).work := by
  obtain ⟨age, _, _, room, inv, _⟩ := h
  have pay := finish_le inv a (by omega)
  simp only [editTicks, editOuter]
  split
  · simp only
    omega
  · obtain ⟨_, _, _, after, _⟩ := inv.edit a (by omega)
    have cost := reset_le after
    simp only [Nat.mul_add (unit p)]
    omega

end Interval.OrderedKeys.Meter
