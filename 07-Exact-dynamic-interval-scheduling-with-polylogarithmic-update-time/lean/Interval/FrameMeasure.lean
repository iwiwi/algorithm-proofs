module

public import Interval.Measure

@[expose] public section

namespace Interval.Meter

def pushTicks (d : Nat) (xs : Pool) (s : Frames) : Nat :=
  3 + s.length + xs.length + packTicks 0 d xs +
    buildTicks d 0 (height d) xs (patches s)

def carryTicks (d r : Nat) (xs : Pool) : Frames → Nat
  | [] => pushTicks d xs []
  | b :: bs =>
    if b.rank = r then
      let ys := b.bag.items
      3 + b.bag.traverse + 2*xs.length + ys.length + carryTicks d (r+1) (xs ++ ys) bs
    else pushTicks d xs (b :: bs)

def liftTicks (d : Nat) (j : Job) (b : Frame) (s t : Frames) : Nat :=
  3 + s.length + t.length +
    reviseTicks d 0 (height d) j b.patch (patches s) (patches t)

def popTicks (d k : Nat) : Frames → Nat
  | [] => 1
  | b :: bs =>
    1 + takeTicks k b.bag +
    match b.bag.take k with
    | some (i, _) => liftTicks d i b bs bs
    | none => popTicks d k bs +
      match pop d k bs with
      | none => 0
      | some (i, u) => liftTicks d i b bs u.frames

variable {d k : Nat} {b : Frame} {s t : Frames}

theorem cleanFrames.tail (e : cleanFrames d (b :: s)) : cleanFrames d s :=
  ⟨fun x m => e.1 x (List.mem_cons_of_mem _ m), fun x m => e.2 x (List.mem_cons_of_mem _ m)⟩

theorem cleanFrames.head (e : cleanFrames d (b :: s)) :
    ready d (height d) b.patch ∧ b.bag.well d :=
  ⟨e.1 _ (List.mem_cons_self ..), e.2 _ (List.mem_cons_self ..)⟩

theorem push_le (r : Nat) (xs : Pool) (c : cleanFrames d s) (len : s.length ≤ d+2) :
    pushTicks d xs s ≤ 64 * price d * (push d r xs s).work := by
  have w := width_le_price d
  have b := build_le 0 xs c.1 (by simpa [patches] using len)
  have p := pack_le 0 d xs
  have charge := Nat.mul_le_mul_right xs.length (show 6*d+1 ≤ 64*price d by omega)
  rw [Nat.add_mul, Nat.mul_assoc 6, Nat.one_mul] at charge
  simp only [pushTicks, push, Nat.mul_add, Nat.mul_one]
  omega

theorem carry_le (r : Nat) (xs : Pool) (c : cleanFrames d s) (len : s.length ≤ d+2) :
    carryTicks d r xs s ≤ 64 * price d * (carry d r xs s).work := by
  induction s generalizing r xs with
  | nil => exact push_le _ _ c len
  | cons b bs ih =>
    simp only [carryTicks, carry]
    split
    · have w := width_le_price d
      have tail := ih (r+1) (xs ++ b.bag.items) c.tail (by rw [List.length_cons] at len; omega)
      have scan := Bag.traverse_le c.head.2
      have charge := Nat.mul_le_mul_right b.bag.items.length (show 3*d+1 ≤ 64*price d by omega)
      have xsCost := Nat.mul_le_mul_right xs.length (show 2 ≤ 64*price d by omega)
      rw [Nat.add_mul, Nat.one_mul] at charge
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · exact push_le _ _ c len

theorem lift_ready (j : Job) (s t : Frames) (readyBag : b.bag.well d)
    (before : ready d (height d) b.patch) (after : cleanFrames d t) :
    cleanFrames d (({ b with patch := (revise d 0 (height d) j b.patch
      (patches s) (patches t)).patch }) :: t) := by
  refine ⟨after.1.push (revise_ready _ _ _ _ before), ?_⟩
  intro f m
  rcases List.mem_cons.mp m with rfl | m
  · exact readyBag
  · exact after.2 _ m

theorem lift_le (j : Job) (k : Nat) (s t : Frames)
    (before : cleanFrames d (b :: s)) (after : cleanFrames d t)
    (ls : s.length ≤ d+2) (lt : t.length ≤ d+2) :
    1 + takeTicks k b.bag + liftTicks d j b s t ≤
    64 * price d * (1 + (revise d 0 (height d) j b.patch (patches s) (patches t)).work) := by
  have w := width_le_price d
  have take := take_le k before.head.2
  have sub := revise_le 0 j before.head.1 before.tail.1 after.1
    (by simpa [patches] using ls) (by simpa [patches] using lt)
  unfold liftTicks
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem pop_le {j : Job} {u : Update} (c : cleanFrames d s) (len : s.length ≤ d+2)
    (eq : pop d k s = some (j,u)) :
    cleanFrames d u.frames ∧ u.frames.length = s.length ∧
    popTicks d k s ≤ 64 * price d * u.work := by
  induction s generalizing j u with
  | nil => simp [pop] at eq
  | cons b bs ih =>
    have ns : bs.length ≤ d+2 := by rw [List.length_cons] at len; omega
    rw [pop] at eq
    rw [popTicks]
    have wb := Bag.take_ok k c.head.2
    cases hit : b.bag.take k <;> rw [hit] at eq wb
    case some v =>
      obtain ⟨i, bag⟩ := v
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      refine ⟨?_, rfl, ?_⟩
      · exact lift_ready (b := {b with bag}) i bs bs wb.2.2.1 c.head.1 c.tail
      · simpa [liftDelete] using lift_le i k bs bs c c.tail ns ns
    case none =>
      cases found : pop d k bs with
      | none => simp [found] at eq
      | some pair =>
        obtain ⟨i, v⟩ := pair
        simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        obtain ⟨ok, same, tail⟩ := ih c.tail ns found
        have el := lift_le i k bs v.frames c ok ns (by omega)
        refine ⟨lift_ready i bs v.frames c.head.2 c.head.1 ok, ?_, ?_⟩
        · simp [liftDelete, same]
        · change 1 + takeTicks k b.bag + (popTicks d k bs + liftTicks d i b bs v.frames) ≤ _
          simp only [liftDelete, Nat.mul_add, Nat.mul_one] at el ⊢
          omega

end Interval.Meter
