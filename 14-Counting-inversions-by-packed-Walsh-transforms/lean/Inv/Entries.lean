module

public import Inv.Assembly
public import Inv.Stream

@[expose] public section
namespace Inv

/-- A binary split has two stable fragments and one internal crossing count. -/
structure Entry where
  cost : Nat
  lc : Nat
  hc : Nat
  lw : Nat
  hw : Nat

def summary (R a : Nat) (xs : List Nat) : Entry :=
  ⟨toll a xs, (low a xs).length, (high a xs).length, pack R (low a xs), pack R (upper a xs)⟩

namespace Entry

def zero : Entry := ⟨0,0,0,0,0⟩

def pushLow (R x : Nat) (e : Entry) : Entry :=
  ⟨e.cost, e.lc+1, e.hc, x+R*e.lw, e.hw⟩

def pushHigh (R a x : Nat) (e : Entry) : Entry :=
  ⟨e.cost+e.lc, e.lc, e.hc+1, e.lw, (x-a)+R*e.hw⟩

structure Fits (q : Scale) (e : Entry) : Prop where
  cost : e.cost ≤ q.L*q.L
  lc : e.lc ≤ q.L
  hc : e.hc ≤ q.L
  lw : e.lw < q.D
  hw : e.hw < q.D

variable {q : Scale} {e : Entry}

theorem Fits.costWord (h : e.Fits q) : e.cost < 2^q.w :=
  q.small (Nat.le_trans h.cost (Nat.le_trans q.sqle (Nat.le_of_lt q.kn)))

theorem Fits.lcWord (h : e.Fits q) : e.lc < 2^q.w :=
  q.small (Nat.le_trans h.lc (Nat.le_of_lt q.lkn))

theorem Fits.hcWord (h : e.Fits q) : e.hc < 2^q.w :=
  q.small (Nat.le_trans h.hc (Nat.le_of_lt q.lkn))

theorem Fits.lwWord (h : e.Fits q) : e.lw < 2^q.w :=
  q.small (Nat.le_trans (Nat.le_of_lt h.lw) q.dn)

theorem Fits.hwWord (h : e.Fits q) : e.hw < 2^q.w :=
  q.small (Nat.le_trans (Nat.le_of_lt h.hw) q.dn)

end Entry

theorem summary_low (R a x : Nat) (xs : List Nat) (h : x < a) :
    summary R a (x::xs) = (summary R a xs).pushLow R x := by
  simp [summary, Entry.pushLow, low, high, upper, toll, pairs, h, Nat.not_le_of_gt h, pack]

theorem summary_high (R a x : Nat) (xs : List Nat) (h : a ≤ x) :
    summary R a (x::xs) = (summary R a xs).pushHigh R a x := by
  simp [summary, Entry.pushHigh, low, high, upper, toll, pairs, h, Nat.not_lt_of_ge h,
    pack, List.countP_eq_length_filter, Nat.add_comm]

theorem summary_fits (q : Scale) (a : Nat) (xs : List Nat)
    (hd : Digits q.R xs) (hlen : xs.length ≤ q.L) : (summary q.R a xs).Fits q := by
  have h := length_split a xs
  exact ⟨Nat.le_trans (toll_le _ _) (Nat.mul_le_mul hlen hlen),
    show (low a xs).length ≤ q.L by omega, show (high a xs).length ≤ q.L by omega,
    (hd.low a).pack_bound q.rpos (by omega),
    (hd.upper a).pack_bound q.rpos (by rw [upper_length]; omega)⟩

def cell (q : Scale) (a z : Nat) := summary q.R a (parse q.R z)

theorem cell_fits {q : Scale} (a : Nat) {z : Nat} (hz : z < q.T) : (cell q a z).Fits q :=
  summary_fits q a _ (parse_digits _ _) (parse_length q.rp hz)

theorem cell_zero {q : Scale} (a : Nat) {z : Nat} (hz : z < q.R) :
    cell q a z = Entry.zero := by
  rw [cell, parse, dite_eq_right (by omega)]
  rfl

theorem cell_low {q : Scale} {a z : Nat} (hz : q.R ≤ z) (h : z%q.R < a) :
    cell q a z = (cell q a (z/q.R)).pushLow q.R (z%q.R) := by
  rw [cell, parse, dite_eq_left ⟨q.rp,hz⟩, summary_low _ _ _ _ h]; rfl

theorem cell_high {q : Scale} {a z : Nat} (hz : q.R ≤ z) (h : a ≤ z%q.R) :
    cell q a z = (cell q a (z/q.R)).pushHigh q.R a (z%q.R) := by
  rw [cell, parse, dite_eq_left ⟨q.rp,hz⟩, summary_high _ _ _ _ h]; rfl

theorem small_cell {q : Scale} {a z : Nat} (ha : a < q.R) (hz : z < q.T) :
    a*q.T+z < q.s := by
  have h := Nat.mul_le_mul_right q.T ha
  rw [Nat.succ_mul] at h
  have := q.table
  have := q.npos
  unfold Scale.s
  omega

namespace RAM

/-- The five logical columns occupy banks 5 through 9. -/
def peek (m : Heap) (i : Nat) : Entry := ⟨m 5 i,m 6 i,m 7 i,m 8 i,m 9 i⟩

def emit (m : Heap) (i : Nat) (e : Entry) : Heap :=
  wr (wr (wr (wr (wr m 5 i e.cost) 6 i e.lc) 7 i e.hc) 8 i e.lw) 9 i e.hw

theorem peek_emit {m : Heap} {i : Nat} {e : Entry} : peek (emit m i e) i = e := by
  simp +decide [emit, peek, wr, put]

theorem peek_else {m : Heap} {i j : Nat} {e : Entry} (h : j ≠ i) :
    peek (emit m i e) j = peek m j := by
  simp +decide [emit, peek, wr, put, h]

/-- Every table address needed by the algorithm has the specified five words. -/
def Table (q : Scale) (m : Heap) : Prop :=
  ∀ a, a < q.R → ∀ z, z < q.T → peek m (a*q.T+z) = cell q a z

theorem Table.read {q : Scale} {m : Heap} {a : Nat} {xs : List Nat} (h : Table q m)
    (ha : a < q.R) (hd : Digits q.R xs) (hl : xs.length ≤ q.L) :
    peek m (a*q.T + tag q.R xs) = summary q.R a xs := by
  rw [h a ha _ (hd.tag_lt q.rp hl), cell, hd.parse_tag q.rp]

theorem Table.keep {q : Scale} {m m' : Heap} (h : Table q m)
    (e : ∀ b : Bank, 5 ≤ b.val → b.val ≤ 9 → m' b = m b) : Table q m' := by
  intro a ha z hz
  rw [← h a ha z hz, peek, peek,
    e 5 (by decide) (by decide), e 6 (by decide) (by decide), e 7 (by decide) (by decide),
    e 8 (by decide) (by decide), e 9 (by decide) (by decide)]

end RAM
end Inv
