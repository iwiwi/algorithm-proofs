module
public import Planar.STile

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QPiece
open scoped Classical
variable {W : Nat} {t : Tile W}

structure Amend (t : Tile W) where
  a : Epoch t
  e : t.D
  v : Nat
  legal : v ≤ t.s.fee

namespace Amend
variable (r : Amend t)
abbrev w := t.s.change r.a.w r.e r.v
def price := max (r.a.hi r.e) r.v
theorem safe : t.legal r.w := t.s.safe r.a.valid _ r.legal
theorem low : r.price ≤ t.s.fee := Nat.max_le.mpr ⟨r.a.legal _,r.legal⟩
def update : Migration :=
  ⟨r.a.d,r.a.p,r.a.ok,r.e,r.price,r.low,Nat.le_max_left ..⟩
def hi := t.s.change r.a.hi r.e r.price
theorem bounded : t.legal r.hi := t.s.safe r.a.legal _ r.low
theorem le (x : t.D) : r.w x ≤ r.hi x := by
  by_cases p : x = r.e
  · simp only [hi,w,Site.change,set,ite_eq_left p];exact Nat.le_max_right ..
  simp only [hi,w,Site.change,set,ite_eq_right p];exact r.a.le _

def keep := r.a.L.length+1 < t.z^2

def more (q : r.keep) : Epoch t where
  w := r.w
  hi := r.hi
  legal := r.bounded
  le := r.le
  L := r.e::r.a.L
  same x h := by
    simp only [List.mem_cons,not_or] at h
    simp only [hi,w,Site.change,set,ite_eq_right h.1];exact r.a.same _ h.2
  short := q
  p := r.update.next
  ok := r.update.ok'

def reset := t.fresh r.w r.safe
def next := if q : r.keep then r.more q else r.reset
def step := t.z^15+r.update.cost
def work := if r.keep then r.step else t.z^17
def bill := t.rate + (t.z^15+r.update.bill)

theorem next_w : r.next.w = r.w := by unfold next;split <;> rfl
theorem next_more (q : r.keep) : r.next = r.more q := dite_eq_left q
theorem next_reset (q : ¬r.keep) : r.next = r.reset := dite_eq_right q
theorem count (q : ¬r.keep) : r.a.L.length+1 = t.z^2 := by
  have := r.a.short;unfold keep at q;omega

theorem amortized : r.work + r.next.credit ≤ r.bill + r.a.credit := by
  by_cases p : r.keep
  · rw [work,ite_eq_left p,r.next_more p]
    have h := r.update.amortized
    change t.z^15+r.update.cost + (r.update.fresh.wallet r.update.next +
      t.rate * (r.a.L.length+1)) ≤ (t.rate + (t.z^15+r.update.bill)) +
        (r.update.a.wallet r.update.p + t.rate*r.a.L.length)
    rw [Nat.mul_add,Nat.mul_one];omega
  · rw [work,ite_eq_right p,r.next_reset p]
    have h : r.reset.credit ≤ t.limit := t.initial _ _
    have c := t.installment
    rw [←r.count p,Nat.mul_succ] at c
    unfold bill Epoch.credit at *
    omega

end Amend

/-- Witnessed from the most recent local restart, independently in each top child. -/
inductive Generated {t : Tile W} : Epoch t → Prop where
  | fresh (w : t.Weight) (l : t.legal w) : Generated (t.fresh w l)
  | more (r : Amend t) (q : r.keep) (a : Generated r.a) : Generated (r.more q)

theorem Generated.next (r : Amend t) (a : Generated r.a) : Generated r.next := by
  by_cases p : r.keep
  · rw [r.next_more p];exact .more r p a
  rw [r.next_reset p];exact .fresh _ _

end Planar.SCPU
