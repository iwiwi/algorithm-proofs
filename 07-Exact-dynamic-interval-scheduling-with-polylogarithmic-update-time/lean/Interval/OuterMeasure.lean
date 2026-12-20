module

public import Interval.RefreshMeasure
public import Interval.Comparison

@[expose] public section

namespace Interval.OrderedKeys.Meter

variable {τ : Domain}
open Interval.Fast.Meter (advanceTicks advance_le)

def unit (p : Params) := 128*((native p).w+1)

/-- Both endpoint insertions, the list length, processing every
refresh, the new label, the inner edit, and a slot-trie update. -/
def finishTicks (p : Params) (s : Core τ) : (Edit τ.T) → Nat
  | .put i =>
    let z := grow s.tree i
    let g := label z.tree (bits p)
    let v := refresh (native p) s.slots g z.moved s.inner
    6 + growTicks s.tree i + z.moved.length +
      refreshTicks (native p) s.slots g z.moved s.inner +
      3*((native p).w+1) + advanceTicks (native p) v.state (.put (g i))
  | .del k =>
    3+((native p).w+1)+advanceTicks (native p) s.inner (.del k)

theorem aggregate {width moves a b c d e : Nat}
    (w : 1 ≤ width) (growth : a ≤ 40*width*(1+moves))
    (refresh : b ≤ 1+8*width*moves+64*width*d)
    (put : c ≤ 64*width*e) :
    6+a+moves+b+3*width+c+4 ≤ 128*width*(d+e+(1+moves)) := by
  have pays := Nat.le_mul_of_pos_left moves w
  rw [Nat.mul_add (40*width), Nat.mul_one, Nat.mul_assoc 40] at growth
  rw [Nat.mul_assoc 8, Nat.mul_assoc 64] at refresh
  rw [Nat.mul_assoc 64] at put
  rw [Nat.mul_assoc 128, Nat.mul_add width, Nat.mul_add width, Nat.mul_add width,
    Nat.mul_one]
  omega

variable {p : Params} {count cash : Nat} {xs : Pool τ.T} {s : Core τ} {i : Job τ.T} {e : Edit τ.T}

theorem finish_put_le (h : Holds p count xs s cash) (a : Legal p.n xs (.put i))
    (room : count+1 ≤ 2*p.n) :
    finishTicks p s (.put i)+4 ≤ unit p * (finishStep p s (.put i)).work := by
  let z := grow s.tree i
  let g := label z.tree (bits p)
  let v := refresh (native p) s.slots g z.moved s.inner
  let u := Fast.advance (native p) v.state (.put (g i))
  have small : s.tree.size+2 < 2^(p.w+3) := by
    have := four_fits p
    have := h.size
    omega
  obtain ⟨shape, code, size, stable, amort, _⟩ :=
    grow_ok (p.w+3) i h.shape h.codes.ord h.codes.all small
  change Embeds z.tree (bits p) (i :: xs) at code
  change z.moved.length + z.tree.credit ≤ s.tree.credit + 12*(p.w+3) at amort
  have old : Embeds z.tree (native p).w xs :=
    ⟨code.ord, code.short, fun j m => code.all j (List.mem_cons_of_mem i m)⟩
  obtain ⟨c, inv, _⟩ := h.ledger
  obtain ⟨⟨cr, refined, cost⟩, used⟩ := refresh_ok (p := native p)
    (queue := z.moved) (g := g) h.live h.handles (label_key _ _) (label_key _ _)
      old.bounded stable inv
  change v.work + cr ≤ c + 2*budget (native p)*z.moved.length at cost
  change v.peak ≤ peak (native p) at used
  have legal : Allowed (native p) (encode z.tree (bits p) xs) (.put (g i)) := by
    have upper := Embeds.bounded (w := native p) code
    refine ⟨⟨?_, ?_, ?_⟩, upper (g i) (List.mem_cons_self ..)⟩
    · unfold g; rw [label_key]; exact a.1
    · unfold g; rw [label_key, keys]; exact a.2.1
    · rw [encode_length]; exact a.2.2
  have left : growTicks s.tree i ≤ 40*((native p).w+1)*(1+z.moved.length) :=
    grow_le h.shape h.codes.ord small
  have mid := refresh_le (p := native p) (queue := z.moved) (g := g)
    h.live h.handles (label_key _ _) (label_key _ _) old.bounded inv
  have right := advance_le refined legal
  exact aggregate (width := (native p).w+1) (Nat.succ_pos _) left mid right

theorem finish_le (h : Holds p count xs s cash) (a : Legal p.n xs e)
    (room : count+1 ≤ 2*p.n) :
    finishTicks p s e + 4 ≤ unit p * (finishStep p s e).work := by
  cases e with
  | put => exact finish_put_le h a room
  | del k =>
    obtain ⟨c, inv, _⟩ := h.ledger
    have legal : Allowed (native p) (encode s.tree (bits p) xs) (.del k) :=
      ⟨by change k ∈ _; rw [keys]; exact a, True.intro⟩
    have hw := advance_le inv legal
    simp only [finishTicks, finishStep, unit, Nat.mul_add (128*((native p).w+1)), Nat.mul_one]
    rw [Nat.mul_assoc 64] at hw
    rw [Nat.mul_assoc 128]
    omega

end Interval.OrderedKeys.Meter
