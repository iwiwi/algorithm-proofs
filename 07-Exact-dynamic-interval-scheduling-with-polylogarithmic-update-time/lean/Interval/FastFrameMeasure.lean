module

public import Interval.FastMeasure

@[expose] public section

namespace Interval.Fast.Meter
open Interval.Meter (packTicks pack_le takeTicks take_le)

def CleanBags (d : Nat) (s : Frames) : Prop := ∀ b ∈ s, b.bag.well d

variable {d a c k : Nat} {p : Pool} {s : Frames} {b : Frame}

theorem CleanBags.tail (h : CleanBags d (b :: s)) : CleanBags d s :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem CleanBags.head (h : CleanBags d (b :: s)) : b.bag.well d :=
  h b (List.mem_cons_self ..)

theorem clean_chain (ch : Chain d a s p c) : CleanBags d s := by
  induction s generalizing a p c with
  | nil => simp [CleanBags]
  | cons b bs ih =>
    obtain ⟨_, w, _, _, _, _, base, _⟩ := ch
    intro i m
    rcases List.mem_cons.mp m with rfl | mb
    · exact w
    · exact ih base _ mb

def gatherTicks : Frames → Nat
  | [] => 1
  | b :: bs => 1 + b.bag.traverse + b.bag.items.length + gatherTicks bs

theorem gather_le (cl : CleanBags d s) :
    gatherTicks s ≤ 1 + 2*s.length + (3*d+1)*(members s).length := by
  induction s with
  | nil => simp [gatherTicks]
  | cons b bs ih =>
    have := ih cl.tail
    have bill := Bag.traverse_le cl.head
    rw [gatherTicks, members, List.length_append, List.length_cons, Nat.mul_add (3*d+1),
      Nat.add_mul (3*d) 1 b.bag.items.length, Nat.one_mul]
    omega

def pushTicks (d : Nat) (xs : Pool) (s : Frames) : Nat :=
  3 + xs.length + packTicks 0 d xs + buildTicks d 0 (height d) xs (current s)

def carryTicks (d r : Nat) (xs : Pool) : Frames → Nat
  | [] => pushTicks d xs []
  | b :: bs =>
    if b.rank = r then
      let ys := b.bag.items
      3 + b.bag.traverse + 2*xs.length + ys.length + carryTicks d (r+1) (xs ++ ys) bs
    else pushTicks d xs (b :: bs)

def liftTicks (d : Nat) (j : Job) (b : Frame) (t : Frames) : Nat :=
  3 + reviseTicks d 0 (height d) j b.patch (current t)

def popTicks (d k : Nat) : Frames → Nat
  | [] => 1
  | b :: bs =>
    1 + takeTicks k b.bag +
    match b.bag.take k with
    | some (i, _) => liftTicks d i b bs
    | none => popTicks d k bs +
      match pop d k bs with
      | none => 0
      | some (i, u) => liftTicks d i b u.frames

theorem push_le (d r : Nat) (xs : Pool) (s : Frames) :
    pushTicks d xs s ≤ 64*(d+1)*(push d r xs s).work := by
  have b := build_le d 0 (height d) xs (current s)
  have p := pack_le 0 d xs
  have charge := Nat.mul_le_mul_right xs.length (show 6*d+1 ≤ 64*(d+1) by omega)
  rw [Nat.add_mul, Nat.mul_assoc 6, Nat.one_mul] at charge
  simp only [pushTicks, push, Nat.mul_add (64*(d+1)), Nat.mul_one]
  omega

theorem carry_le (r : Nat) (xs : Pool) (c : CleanBags d s) :
    carryTicks d r xs s ≤ 64*(d+1)*(carry d r xs s).work := by
  induction s generalizing r xs with
  | nil => exact push_le ..
  | cons b bs ih =>
    simp only [carryTicks, carry]
    split
    · have tail := ih (r+1) (xs ++ b.bag.items) c.tail
      have scan := Bag.traverse_le c.head
      have charge := Nat.mul_le_mul_right b.bag.items.length (show 3*d+1 ≤ 64*(d+1) by omega)
      have xsCost := Nat.mul_le_mul_right xs.length (show 2 ≤ 64*(d+1) by omega)
      rw [Nat.add_mul, Nat.one_mul] at charge
      simp only [Nat.mul_add (64*(d+1)), Nat.mul_one]
      omega
    · exact push_le ..

theorem lift_le (j : Job) (k : Nat) (t : Frames)
    (wb : b.bag.well d) :
    1 + takeTicks k b.bag + liftTicks d j b t ≤
    64*(d+1)*(1 + (revise d 0 (height d) j b.patch (current t)).work) := by
  have take := take_le k wb
  have sub := revise_le d 0 (height d) j b.patch (current t)
  unfold liftTicks
  rw [Nat.mul_add (64*(d+1)), Nat.mul_one]
  omega

theorem pop_le {j : Job} {u : Update} (c : CleanBags d s)
    (eq : pop d k s = some (j,u)) :
    popTicks d k s ≤ 64*(d+1)*u.work := by
  induction s generalizing j u with
  | nil => simp [pop] at eq
  | cons b bs ih =>
    rw [pop] at eq
    rw [popTicks]
    cases hit : b.bag.take k <;> rw [hit] at eq
    case some v =>
      obtain ⟨i, bag⟩ := v
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      simpa [liftDelete] using lift_le i k bs c.head
    case none =>
      cases found : pop d k bs with
      | none => simp [found] at eq
      | some pair =>
        obtain ⟨i, v⟩ := pair
        simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        have tail := ih c.tail found
        have el := lift_le i k v.frames c.head
        change 1 + takeTicks k b.bag + (popTicks d k bs + liftTicks d i b v.frames) ≤ _
        simp only [liftDelete, Nat.mul_add (64*(d+1)), Nat.mul_one] at el ⊢
        omega

end Interval.Fast.Meter
