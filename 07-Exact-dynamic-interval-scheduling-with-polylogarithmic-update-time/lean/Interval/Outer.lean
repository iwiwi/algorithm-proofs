module

public import Interval.Refresh

@[expose] public section

/-!
Outer block units. A block includes a width-bounded path or a constant
number of list operations per path level. A token that is moved can
trigger up to two native edits. The native price in this file is still
in raw blocks. A single width multiplier is applied at the end.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

def bits (p : Params) := 3 * (p.w+3)

def width (p : Params) := bits p + 1

def native (p : Params) : Params :=
  ⟨p.n,bits p,p.pos,Nat.le_trans p.fits
    (Nat.pow_le_pow_right (by decide) (show p.w ≤ bits p by unfold bits; omega))⟩

def rate (p : Params) := 1 + 12*(p.w+3)

def tokenBill (p : Params) := 1 + 2*budget (native p)

def income (p : Params) := 32768*(width p)^3

def capacity (p : Params) := 4096 * Fast.scale (bits p) p.n

theorem four_fits (p : Params) : 4*p.n < 2^(p.w+3) := by
  have := p.fits
  have := p.pos
  rw [Nat.pow_add, show 2^3 = 8 by decide]
  omega

theorem cost_rates (p : Params) :
    rate p ≤ 4 * width p ∧
    tokenBill p * rate p ≤ income p ∧
    budget (native p) + 10 ≤ income p ∧ 10 ≤ income p := by
  let w := width p
  have pos : 0 < w := Nat.succ_pos _
  have one : 1 ≤ w^2 := Nat.pow_pos pos
  have two : w^2 ≤ w^3 := Nat.pow_le_pow_right pos (by decide)
  have rateB : rate p ≤ 4*w := by unfold rate w width bits; omega
  have eq : budget (native p) = 2048*w^2 := by
    unfold budget Fast.budget
    rw [← Nat.mul_assoc]
    rfl
  have tok : tokenBill p ≤ 4097*w^2 := by unfold tokenBill; omega
  have bill := Nat.mul_le_mul tok rateB
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_succ] at bill
  change tokenBill p * rate p ≤ 16388*w^3 at bill
  change _ ∧ _ ≤ 32768*w^3 ∧ _ ≤ 32768*w^3 ∧ 10 ≤ 32768*w^3
  exact ⟨rateB, by omega, by omega, by omega⟩

theorem resident {p : Params} {count used : Nat}
    (bound : count ≤ 2*p.n) (charge : used ≤ 1 + rate p * count) :
    used + peak (native p) ≤ capacity p := by
  have cap := Nat.mul_le_mul (cost_rates p).1 bound
  rw [Nat.mul_mul_mul_comm] at cap
  have h := Fast.scale_le (bits p) p.n
  change used + 2048*Fast.scale (bits p) p.n ≤ 4096*Fast.scale (bits p) p.n
  have eq : Fast.scale (bits p) p.n = width p * p.n + width p := Nat.mul_succ _ _
  omega

structure Core (τ : Domain) where
  tree : Tree τ
  slots : Slots τ
  inner : Fast.Store
  used : Nat

/-- count is the number of initial jobs plus edits since opening. -/
structure Holds (p : Params) (count : Nat) (xs : Pool τ.T) (s : Core τ) (cash : Nat) : Prop where
  live : Valid p.n xs
  shape : s.tree.balanced
  size : s.tree.size ≤ 2*count
  codes : Embeds s.tree (bits p) xs
  handles : Tracks (native p) s.slots xs
  space : s.used + s.tree.credit ≤ 1 + rate p * count
  ledger : ∃ c, Fast.Invariant (native p) (encode s.tree (bits p) xs) s.inner c ∧
    cash = c + tokenBill p * s.tree.credit

def finishStep (p : Params) (s : Core τ) (e : Edit τ.T) : Result (Core τ) :=
  match e with
  | .put i =>
    let z := grow s.tree i
    let transform := label z.tree (bits p)
    let change := refresh (native p) s.slots transform z.moved s.inner
    let v := merge change (Fast.advance (native p) change.state (.put (transform i)))
    let spent := s.used + (1+z.moved.length)
    ⟨⟨z.tree, s.slots.set (some i) (bits p) i.key, v.state, spent⟩,
      v.answer, v.work + (1+z.moved.length), spent + v.peak⟩
  | .del k =>
    let v := Fast.advance (native p) s.inner (.del k)
    ⟨⟨s.tree, s.slots.set none (bits p) k, v.state, s.used+1⟩,
      v.answer, v.work + 1, (s.used+1) + v.peak⟩

variable {p : Params} {count cash : Nat} {xs ys : Pool τ.T} {s : Core τ}

theorem Holds.perm (h : Holds p count xs s cash) (pm : xs.Perm ys) :
    Holds p count ys s cash := by
  obtain ⟨v, shape, size, codes, handles, space, c, inv, eq⟩ := h
  refine ⟨⟨(pm.map _).nodup v.1, by rw [← pm.length_eq]; exact v.2.1,
      fun i m => v.2.2 i (pm.symm.subset m)⟩, shape, size,
    ⟨codes.ord, codes.short, fun i m => codes.all i (pm.symm.subset m)⟩, ?_, space, c,
      swap_order inv (pm.map _), eq⟩
  intro k low i
  rw [handles k low, pm.mem_iff]

theorem Holds.recover (h : Holds p count xs s cash) :
    ((Fast.members s.inner.frames).filterMap (original (bits p) s.slots)).Perm xs := by
  obtain ⟨c, inv, _⟩ := h.ledger
  obtain ⟨c', r, _⟩ := inv.ledger
  have pm := r.contents.filterMap (original (bits p) s.slots)
  have eq := h.handles.restore h.live s.tree (bits p)
  rw [show (native p).w = bits p from rfl] at eq
  rw [eq] at pm
  exact pm

end Interval.OrderedKeys
