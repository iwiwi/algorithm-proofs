module

public import Sorting.Pooling.Frame

@[expose] public section

/-!
# Pending searches in a growing chain
-/

namespace Sorting.Live
open Finset

noncomputable section


/-- Level j has nominal length D j and charge price j. Its left endpoints
are unrestricted. Groups use an additional relative width 2/t. -/
structure Board where
  J : ℕ
  t : ℕ
  H : ℕ
  m : ℕ
  N : ℝ
  G : ℕ
  σ : ℝ
  D : Fin J → ℝ
  price : Fin J → ℝ
  top : Fin J
  tp : 10 ≤ t
  hp : 0 < H
  gp : 0 < G
  np : 1 ≤ N
  sp : 0 < σ
  initial : D top = N
  spans : ∀ j, N ≤ D j*G
  one : ∀ j, 1 ≤ D j
  fits : ∀ j, lg (D j) ≤ price j
  room : ∀ j, (2:ℝ)*H ≤ σ*D j
  mass : (m:ℝ) ≤ σ*N
  batch : (m:ℝ) ≤ N
  penalty : lg (m+2:ℝ) + 1 ≤ t

namespace Board
variable (q : Board)

abbrev Level := Fin q.J
def W (j : q.Level) := q.D j / q.t
def L (j : q.Level) := q.D j + 2*q.W j
def rate (j : q.Level) := (q.t:ℝ)/q.W j

theorem ten : 10 ≤ (q.t:ℝ) := by exact_mod_cast q.tp
theorem pos : 0 < (q.t:ℝ) := by linarith only [q.ten]
theorem np' : 0 < q.N := zero_lt_one.trans_le q.np
theorem dp (j : q.Level) : 0 < q.D j := zero_lt_one.trans_le (q.one j)
theorem wp (j : q.Level) : 0 < q.W j := div_pos (q.dp _) q.pos
theorem rp (j : q.Level) : 0 < q.rate j := div_pos q.pos (q.wp j)
theorem price_nn (j : q.Level) : 0 ≤ q.price j := (lg_nonneg (q.one j)).trans (q.fits j)
theorem wd (j : q.Level) : q.W j ≤ q.D j :=
  div_le_self (q.dp j).le (by linarith only [q.ten])
theorem tw (j : q.Level) : (q.t:ℝ)*q.W j = q.D j := mul_div_cancel₀ _ q.pos.ne'
theorem rw' (j : q.Level) : q.rate j*q.W j = q.t := div_mul_cancel₀ _ (q.wp _).ne'

/-- A pending label has a left endpoint, a nominal length and a count of
insertions that have used some of its slack. A ready label can be inserted
with at most k comparisons. -/
inductive Slot (q : Board) where
  | wait (j : q.Level) (a e : ℝ)
  | ready (k : ℕ)

def extra (j : q.Level) (e : ℝ) := min (q.t:ℝ) (q.rate j*e)
def fee : q.Slot → ℝ
  | .wait j _ e => q.price j + q.extra j e
  | .ready k => k

variable {q}

def Slot.look (x : q.Slot) : ℝ := match x with
  | .wait _ a _ => a
  | .ready _ => 0

def Slot.level (x : q.Slot) : Option q.Level := match x with
  | .wait j _ e => if e < q.W j then some j else none
  | .ready _ => none

def Slot.done (x : q.Slot) : Prop := match x with
  | .wait .. => False
  | .ready _ => True

namespace Slot
instance instDone (x : q.Slot) : Decidable x.done := by
  cases x <;> unfold done <;> infer_instance

@[simp] theorem wait_level {j : q.Level} {a e : ℝ} :
    (Slot.wait j a e).level = some j ↔ e < q.W j := by
  simp [level]

theorem unpack {x : q.Slot} {j : q.Level} (h : x.level = some j) :
    ∃ e < q.W j, x = .wait j x.look e := by
  cases x with
  | ready k => simp [level] at h
  | wait l a e =>
    simp only [level] at h
    split at h
    next h' => cases h;exact ⟨e,h',rfl⟩
    next => contradiction

end Slot

variable {n : ℕ}

abbrev Map (q : Board) (n : ℕ) := Fin n → q.Slot

def due (u : Finset (Fin n)) (f : q.Map n) := u.filter (fun x => (f x).done)

def Cert (q : Board) (P : Promise n) (r : Finset (Fin n)) (l d : ℕ) (x : Fin n) :
    q.Slot → Prop
  | .wait j a e => 0 ≤ a ∧ 0 ≤ e ∧ e + l ≤ q.m ∧
      ∀ ρ, P ρ → a ≤ (gap r x ρ : ℝ) ∧ (gap r x ρ : ℝ) < a + q.D j + e
  | .ready k => Window P r x k d

def Sound (P : Promise n) (r u : Finset (Fin n)) (f : q.Map n) :=
  ∀ x ∈ u, q.Cert P r u.card (due u f).card x (f x)

def Φ (u : Finset (Fin n)) (f : q.Map n) := ∑ x ∈ u, q.fee (f x)

def Zone (s : q.Slot) (j : q.Level) (a : ℝ) :=
  s.level = some j ∧ a ≤ s.look ∧ s.look ≤ a + q.W j

def Block (v : Finset (Fin n)) (f : q.Map n) (j : q.Level) :=
  ∃ a : ℝ, ∀ x ∈ v, Zone (f x) j a

def Packed (u : Finset (Fin n)) (f : q.Map n) :=
  ∀ (j : q.Level) (v : Finset (Fin n)), v ⊆ u → Block v f j → (v.card:ℝ) ≤ q.σ*q.D j

def Stable (u : Finset (Fin n)) (f : q.Map n) (j : q.Level) :=
  ∀ v ⊆ u, Block v f j → v.card < q.H

end Board

end
end Sorting.Live
