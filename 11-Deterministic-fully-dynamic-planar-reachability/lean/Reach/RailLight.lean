module
public import Reach.RelayCharge

@[expose] public section

/-! A class is closed when it has few reserve incidences and few promoted homes. Singleton stars stay closed after repeated edits. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

def width (a R : Nat) := a + baseFee R
def markup (b : Nat) := b*b+b
def line (a R b : Nat) := width a R + markup b
def tariff (a R b : Nat) := (markup b+1)*(line a R b+1)
def light (S T B a b k i) :=
  mass S T k i ≤ a ∧ (k=0 ∨ hits S T k i B ≤ b)
def test (S T B a b k i) :=
  decide (mass S T k i ≤ a) && (decide (k=0) || decide (hits S T k i B ≤ b))

theorem test_true {B : List Nat} : test S T B a b k i = true ↔ light S T B a b k i := by
  simp [test,light]

theorem markup_le (b) : b ≤ markup b := Nat.le_add_left ..
theorem tariff_le (a R b) : line a R b ≤ tariff a R b :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

variable {B : List Nat}

theorem promoted (s : light S T B a b k i) (p : 0 < b) :
    (homes S T k i B).length ≤ b := by
  rcases s.2 with rfl|u
  · exact Nat.le_trans (leaf_homes ..) p
  exact Nat.le_trans (home_le ..) u

theorem sq_le {X : List Nat} (q : X.length ≤ b) : Promote.squareCost X ≤ markup b :=
  Nat.add_le_add (Nat.mul_le_mul q q) q

theorem Ready.star (q : Ready S T R) (d : 6 ≤ a) (m : present S T 0 i) :
    light S T B a b 0 i :=
  ⟨Nat.le_trans (mass_le ..) (Nat.le_trans (q.leaf m) d),.inl rfl⟩

theorem Ready.light_allow (q : Ready S T R) (l : light S T B a b k i) (m : present S T k i) :
    Allow S T k i (width a R) := by
  have z := q.mass_allow m
  have w := Nat.add_le_add_right l.1 (baseFee R)
  exact ⟨Nat.le_trans z.self w,Nat.le_trans z.cards
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _),fun _ v => Nat.le_trans (z.subs _ v) w⟩

theorem hits_child (q : Ready S T R) (u : Legal S T B) (m : n ∈ children S T k i) :
    hits S T (k-1) n B ≤ hits S T k i B := by
  let w := Classical.choice q
  have z : members S T (k-1) n B =
      (members S T k i B).filter (belongs S T (k-1) n) := by
    rw [members,members,List.filter_filter]
    apply List.filter_congr
    intro x l
    obtain ⟨y,rfl⟩ := w.g.vertex (u _ l)
    by_cases a : idAt w.v S T (k-1) y = n
    · have t : belongs S T k i (w.v y) = true := decide_eq_true (w.g.dependency (child_dep m) a)
      rw [t,Bool.and_true]
    have t : belongs S T (k-1) n (w.v y) = false := decide_eq_false a
    rw [t,Bool.false_and]
  unfold hits; rw [z]; exact List.length_filter_le ..

theorem Ready.light_child (q : Ready S T R) (u : Legal S T B) (m : n ∈ children S T k i)
    (l : light S T B a b k i) : light S T B a b (k-1) n :=
  ⟨Nat.le_trans (q.below m) l.1,.inr (Nat.le_trans (hits_child q u m)
    (l.2.resolve_left (by have := child_lt m; omega)))⟩

end
end Reach.Rails
