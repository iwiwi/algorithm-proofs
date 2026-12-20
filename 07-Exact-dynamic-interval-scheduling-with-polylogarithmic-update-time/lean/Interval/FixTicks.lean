module

public import Interval.DecisionTicks

@[expose] public section

/-! A paired execution returns the original result and a separate
structural charge. Its subcalls are evaluated once before combining. -/
namespace Interval.Direct

structure Costed (α : Type) where
  value : α
  ticks : Nat

variable {τ : Domain}

def tariff (w : Params) := 512*line w

def Accounts {α : Type} (w : Params) (v : α) (blocks : Nat) (r : Costed α) : Prop :=
  r.value = v ∧ r.ticks ≤ tariff w * blocks

theorem tariff_pos (w : Params) : 1 ≤ tariff w := by unfold tariff line; omega

namespace Meter

def repair (test : Test τ) (price : Tick.Price τ) :
    Nat → Point τ → Point τ → Costed (Fix τ)
  | 0, _, _ => ⟨⟨inheritBase (.run none),1,0⟩,1⟩
  | n+1, a, b =>
    let cost := 1 + price a b
    match test a b with
    | .use z => ⟨⟨z,1,0⟩,cost⟩
    | .cut k =>
      let l := repair test price n a k.prev
      let r := repair test price n k b
      ⟨combine k l.value r.value,cost+l.ticks+r.ticks⟩

def fix (w : Params) (b : Point τ) (test : Test τ) (price : Tick.Price τ) : Costed (Fix τ) :=
  let z := repair test price (fuel w) .bot b
  ⟨z.value,z.ticks + z.value.gluing⟩

theorem repair_eq (test : Test τ) (price : Tick.Price τ) (n : Nat) (a b : Point τ) :
    (repair test price n a b).value = Direct.repair test n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [repair,Direct.repair]
    cases test a b <;> simp only [ih]

variable {w : Params} {price : Tick.Price τ}

theorem repair_le (test : Test τ) (cheap : ∀ a b, price a b ≤ 160*line w)
    (n : Nat) (a b : Point τ) :
    (repair test price n a b).ticks ≤ (1+160*line w)*(Direct.repair test n a b).visits := by
  induction n generalizing a b with
  | zero =>
    rw [repair,Direct.repair]; simp
  | succ n ih =>
    rw [repair,Direct.repair]
    have := cheap a b
    cases test a b with
    | use => simp only [Nat.mul_one]; omega
    | cut k =>
      have := ih a k.prev
      have := ih k b
      simp only [combine]
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega

theorem fix_ok (test : Test τ) (b : Point τ)
    (cheap : ∀ x y, price x y ≤ 160*line w) :
    Accounts w (Direct.fix w b test) ((Direct.fix w b test).blocks w)
      (fix w b test price) := by
  simp only [Accounts,fix,repair_eq,Direct.fix]
  have bill := repair_le test cheap (fuel w) .bot b
  generalize Direct.repair test (fuel w) .bot b = v at *
  have spare : 1+160*line w + 46*(depth w+1) ≤ tariff w := by
    unfold tariff line depth; omega
  have cap := Nat.mul_le_mul_right v.visits spare
  have excess := Nat.mul_le_mul_right
    (v.gluing - 46*(depth w+1)*v.visits) (tariff_pos w)
  rw [Nat.add_mul] at cap
  rw [Nat.one_mul] at excess
  have glue : v.gluing ≤ 46*(depth w+1)*v.visits +
      (v.gluing - 46*(depth w+1)*v.visits) := by omega
  rw [Fix.blocks,Nat.mul_add]
  refine ⟨True.intro,?_⟩
  exact Nat.le_trans (Nat.add_le_add bill glue)
    (by rw [← Nat.add_assoc]; exact Nat.add_le_add cap excess)

end Meter
end Interval.Direct
