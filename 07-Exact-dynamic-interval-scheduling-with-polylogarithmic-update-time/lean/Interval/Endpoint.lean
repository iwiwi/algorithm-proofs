module

public import Interval.Packing

@[expose] public section

/-!
External time keys. There is no arithmetic, designated first element,
finite-universe bound or discreteness assumption. A strict comparison
suffices to decide equality and the half-open compatibility test.
-/
namespace Interval

structure Domain where
  T : Type
  lt : T → T → Prop
  test : DecidableRel lt
  irrefl : ∀ a, ¬lt a a
  chain : ∀ {a b c}, lt a b → lt b c → lt a c
  antisymm : ∀ {a b}, ¬lt a b → ¬lt b a → a = b

namespace Domain

instance (s : Domain) : LT s.T := ⟨s.lt⟩
instance (s : Domain) : LE s.T := ⟨fun a b => ¬s.lt b a⟩
instance (s : Domain) : DecidableLT s.T := s.test
instance (s : Domain) : DecidableLE s.T :=
  fun x y => inferInstanceAs (Decidable (¬ y < x))

instance (s : Domain) : DecidableEq s.T := fun a b =>
  if h : a < b then .isFalse (fun e => s.irrefl a (e ▸ h))
  else if g : b < a then .isFalse (fun e => s.irrefl b (e ▸ g))
  else .isTrue (s.antisymm h g)

def natural : Domain where
  T := Nat
  lt := (· < ·)
  test := inferInstanceAs (DecidableLT Nat)
  irrefl := Nat.lt_irrefl
  chain := Nat.lt_trans
  antisymm := by intros; omega

def integer : Domain where
  T := Int
  lt := (· < ·)
  test := inferInstanceAs (DecidableLT Int)
  irrefl := Int.lt_irrefl
  chain := Int.lt_trans
  antisymm := by intros; omega

variable {s : Domain} {x y z : s.T}

theorem strict (a : x < y) : ¬y < x := fun b => s.irrefl x (s.chain a b)

theorem apart (a : ¬x ≤ y) : y < x := Decidable.byContradiction a

theorem compare (a b : s.T) : a < b ∨ a = b ∨ b < a := by
  by_cases l : a < b
  · exact .inl l
  by_cases r : b < a
  · exact .inr (.inr r)
  exact .inr (.inl (s.antisymm l r))

theorem le_cases (h : x ≤ y) : x < y ∨ x = y := by
  rcases compare x y with t | t | t
  · exact .inl t
  · exact .inr t
  · exact False.elim (h t)

theorem le_chain (a : x ≤ y) (b : y ≤ z) : x ≤ z := by
  rcases le_cases a with u | rfl
  · rcases le_cases b with v | rfl
    · exact strict (s.chain u v)
    · exact a
  · exact b

theorem le_strict (a : x ≤ y) (b : y < z) : x < z := by
  rcases le_cases a with u | rfl
  · exact s.chain u b
  · exact b

theorem strict_le (a : x < y) (b : y ≤ z) : x < z := by
  rcases le_cases b with u | rfl
  · exact s.chain a u
  · exact a

theorem refl_le (x : s.T) : x ≤ x := s.irrefl x

/-- Works for dense orders and also for lines with gaps. -/
theorem half_open (i j : Job s.T) :
    Compatible i j ↔ ¬ ∃ t, i.l ≤ t ∧ t < i.r ∧ j.l ≤ t ∧ t < j.r := by
  constructor
  · rintro (left | right) ⟨t, il, ir, jl, jr⟩
    · exact left (le_strict jl ir)
    · exact right (le_strict il jr)
  · intro avoid
    by_cases a : i.r ≤ j.l
    · exact .inl a
    by_cases b : j.r ≤ i.l
    · exact .inr b
    by_cases c : i.l ≤ j.l
    · exact False.elim (avoid ⟨j.l,c,apart a,refl_le _,j.pos⟩)
    · exact False.elim (avoid ⟨i.l,refl_le _,i.pos,strict (apart c),apart b⟩)

end Domain

def answerChecks {τ : Domain} {S : Type} (m : Machine S τ.T) (p : Params)
    (space : Nat) (s : Pool τ.T) (r : Result S) (budget : Nat) : List (Edit τ.T) → Prop
  | [] => MaximumPacking s r.answer ∧ r.peak ≤ space ∧ r.work ≤ budget
  | e :: es => MaximumPacking s r.answer ∧ r.peak ≤ space ∧ r.work ≤ budget ∧
      answerChecks m p space (applyEdit s e) (m.step p r.state e) (budget - r.work) es

end Interval
