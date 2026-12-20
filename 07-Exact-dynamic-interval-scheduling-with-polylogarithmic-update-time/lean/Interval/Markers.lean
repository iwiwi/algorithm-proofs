module

public import Interval.Comparison

@[expose] public section

/-!
The executable coordinates below are a sentinel and three consecutive
positions of each raw key. A list called X is used only for proofs. It
can include all times mentioned before the next reset.
-/
namespace Interval.Direct

variable {τ : Domain}

abbrev Times (τ : Domain) := List τ.T

def rank (X : Times τ) (u : τ.T) := X.countP fun t => decide (t < u)

variable {X : Times τ} {u v : τ.T}

theorem rank_mono (X : Times τ) (lt : u < v) : rank X u ≤ rank X v := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons t xs ih =>
    simp only [rank, List.countP_cons, decide_eq_true_eq] at ih ⊢
    by_cases h : t < u
    · rw [if_pos h, if_pos (show t < v from τ.chain h lt)]; omega
    · rw [if_neg h]; omega

theorem rank_lt (xu : u ∈ X) (lt : u < v) : rank X u < rank X v := by
  induction X with
  | nil => contradiction
  | cons t xs ih =>
    have base := rank_mono xs lt
    rcases List.mem_cons.mp xu with rfl | m
    · simp only [rank, List.countP_cons, decide_eq_true_eq, if_pos lt, if_neg (show ¬u < u from τ.irrefl _)] at *
      omega
    have strict := ih m
    simp only [rank, List.countP_cons, decide_eq_true_eq] at strict ⊢
    by_cases h : t < u
    · rw [if_pos h, if_pos (show t < v from τ.chain h lt)]; omega
    · rw [if_neg h]; omega

inductive Point (τ : Domain) where
  | bot
  | atKey (u : τ.T) (side : Nat)
deriving DecidableEq, Inhabited

namespace Point

def center (u : τ.T) : Point τ := .atKey u 1

def prev : Point τ → Point τ
  | .bot => .bot
  | .atKey t s => .atKey t (s-1)

def next : Point τ → Point τ
  | .bot => .bot
  | .atKey t s => .atKey t (s+1)

def lt : Point τ → Point τ → Bool
  | _, .bot => false
  | .bot, .atKey .. => true
  | .atKey x s, .atKey y t => decide (x < y ∨ x = y ∧ s < t)

def val (X : Times τ) : Point τ → Nat
  | .bot => 0
  | .atKey u s => 3 * rank X u + 1 + s

def Ok (X : Times τ) : Point τ → Prop
  | .bot => True
  | .atKey u s => u ∈ X ∧ s ≤ 2

def Low (X : Times τ) : Point τ → Prop
  | .bot => True
  | .atKey u s => u ∈ X ∧ 1 ≤ s ∧ s ≤ 2

def Real (X : Times τ) : Point τ → Prop
  | .bot => False
  | .atKey u s => u ∈ X ∧ s = 1

variable {x y : Point τ}

theorem Low.ok (h : x.Low X) : x.Ok X := by
  cases x
  · trivial
  · exact ⟨h.1, h.2.2⟩

theorem Real.low (h : x.Real X) : x.Low X := by
  cases x
  · contradiction
  · exact ⟨h.1, Nat.le_of_eq h.2.symm, Nat.le_trans (Nat.le_of_eq h.2) (by decide)⟩

theorem Real.next_low (h : x.Real X) : x.next.Low X ∧ x.next.val X = x.val X + 1 := by
  cases x
  · contradiction
  · simp only [Real] at h
    simp [Low, val, next, h.1, h.2, Nat.add_assoc]

theorem Low.pred (h : x.Low X) (pos : 0 < x.val X) :
    x.prev.Ok X ∧ x.prev.val X + 1 = x.val X := by
  cases x
  · contradiction
  · simp only [Low] at h
    simp only [prev, val, Ok]
    exact ⟨⟨h.1, by omega⟩, by omega⟩

theorem Ok.bound (h : x.Ok X) : x.val X ≤ 3*X.length + 3 := by
  cases x
  · exact Nat.zero_le _
  · rename_i t s
    have le : rank X t ≤ X.length := List.countP_le_length
    simp only [Ok] at h
    rw [val]
    omega

theorem lt_iff (hx : x.Ok X) (hy : y.Ok X) :
    x.lt y = true ↔ x.val X < y.val X := by
  cases x <;> cases y <;> simp only [lt, val, decide_eq_true_eq]
  · decide
  · exact iff_of_true True.intro (by omega)
  · exact iff_of_false (by decide) (by omega)
  · rename_i x s y t
    simp only [Ok] at hx hy
    rcases Domain.compare x y with h | rfl | h
    · have := rank_lt hx.1 h
      exact iff_of_true (.inl h) (by omega)
    · simp only [show ¬x < x from τ.irrefl _, false_or, true_and, Nat.add_lt_add_iff_left]
    · have := rank_lt hy.1 h
      exact iff_of_false (fun r => by
        rcases r with b | ⟨rfl,_⟩
        · exact Domain.strict h b
        · exact τ.irrefl _ h) (by omega)

theorem eq_iff (hx : x.Ok X) (hy : y.Ok X) :
    x = y ↔ x.val X = y.val X := by
  constructor
  · exact fun e => congrArg (val X) e
  intro e
  cases x <;> cases y <;> simp only [val] at e
  · rfl
  · omega
  · omega
  · rename_i x s y t
    simp only [Ok] at hx hy
    rcases Domain.compare x y with h | rfl | h
    · have := rank_lt hx.1 h; omega
    · rw [show s = t by omega]
    · have := rank_lt hy.1 h; omega

end Point

structure Value (τ : Domain) where
  count : Nat
  last : Point τ
deriving Inhabited

abbrev Tag (τ : Domain) := Option (Value τ)

def Value.add (o : Value τ) (k : Nat) : Value τ := ⟨k + o.count, o.last⟩

def Value.val (X : Times τ) (o : Value τ) : Out := ⟨o.count,o.last.val X⟩

def tagVal (X : Times τ) (e : Tag τ) := e.map (Value.val X)

def Safe (X : Times τ) : Tag τ → Prop
  | none => True
  | some o => 0 < o.count ∧ o.last.Real X

structure Represents (X : Times τ) (x : Point τ) (v : Value τ) (y : Out) : Prop where
  eq : v.val X = y
  ok : v.last.Ok X
  zero : v.count = 0 → v.last = x
  real : 0 < v.count → v.last.Real X

variable {x : Point τ} {w : Value τ} {y : Out}

theorem Represents.count (h : Represents X x w y) : w.count = y.count :=
  congrArg Out.count h.eq

theorem Represents.last (h : Represents X x w y) : w.last.val X = y.last :=
  congrArg Out.last h.eq

theorem Represents.asReal (h : Represents X x w y) (hx : x.Real X) : w.last.Real X := by
  by_cases z : w.count = 0
  · rw [h.zero z]; exact hx
  exact h.real (Nat.pos_of_ne_zero z)

theorem Represents.add {z : Value τ} {u : Out}
    (h : Represents X x w y) (k : Represents X w.last z u) :
    Represents X x (z.add w.count) (u.add y.count) := by
  refine ⟨?_, k.ok, ?_, ?_⟩
  · rw [← h.eq, ← k.eq]; rfl
  · simp only [Value.add]
    intro e
    rw [k.zero (by omega), h.zero (by omega)]
  · simp only [Value.add]
    intro e
    by_cases a : 0 < z.count
    · exact k.real a
    rw [k.zero (by omega)]
    exact h.real (by omega)

end Interval.Direct
