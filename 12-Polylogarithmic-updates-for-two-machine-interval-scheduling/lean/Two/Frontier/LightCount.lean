module
public import Two.Frontier.SignRate

@[expose] public section
namespace Two
open Keys Duo Change Lamp

/-- Charge only the activations that are not already accounted for
by the two ordinary maps. -/
def Lamp.spill (x : Lamp) := x.onSet.diff x.seen.fronts

theorem Lamp.spill_le (x : Lamp) : x.spill.size ≤ x.onSet.size :=
  card_mono (fun _ h => ((mem_diff ..).mp h).1)

/-- These two tag counts are independent of changes to the third coordinate.
Hence the alarm bound does not feed back into itself. -/
structure Duo.Marks.Light (H h n : Nat) (x : Marks) : Prop where
  front : x.fronts.size ≤ h*amp H 17 0 n+1
  high : x.high.size ≤ h*amp H 19 1 n+1

theorem Duo.Marks.Tiny.light {s : Marks} (h : s.Tiny) (H d n : Nat) : s.Light H d n :=
  ⟨Nat.le_trans h.1 (Nat.le_add_left ..), Nat.le_trans h.2.1 (Nat.le_add_left ..)⟩

namespace Station

variable {P : Int} {b : Bool} {H h f i j a c u : Nat} {s : Station}

theorem union_spill (s : Station) :
    (s.raw.fronts.union s.active).size ≤ s.raw.fronts.size + s.site.base.spill.size := by
  have eq : s.raw.fronts.union s.active = s.raw.fronts.union s.site.base.spill := by
    ext
    simp only [raw,active,spill,mem_diff,mem_union]; grind
  rw [eq]
  exact card_union ..

theorem Account.primary (p : Large H) (len : h+1 ≤ H)
    (x : s.left.signs.Light H h i) (y : s.right.signs.Light H h j) (e : i+j ≤ f)
    (hot : s.site.mature → 1 ≤ f) (v : s.Ready P b)
    (extra : s.site.base.spill.size ≤ amp H 16 0 f+1)
    (m : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u) :
    s.marks.Light H (h+1) f ∧ s.active.size ≤ amp H 18 1 f+1 ∧
    s.raw.high.size ≤ amp H 21 2 f+14 := by
  have g : h ≤ H := Nat.le_trans (Nat.le_succ _) len
  have q := placards_limits P s.left.duo s.right.duo s.right.val s.left.signs s.right.signs
  have t : (s.tags P).base.mass ≤ s.left.signs.fronts.size+s.right.signs.fronts.size := q.1
  have r : (s.tags P).mid.mass ≤ s.left.signs.high.size+s.right.signs.high.size+
      11*s.left.signs.fronts.size+s.right.signs.fronts.size := q.2.1
  have := amp_dist H h 17 0 e
  have := amp_dist H h 19 1 e
  have := amp_hm g 17 0 f
  have := amp_hm g 19 1 f
  have := amp_hm len 17 0 f
  have := p.raise (show 5 ≤ 16 by decide) (show 0 ≤ 0 by decide) f
  have := p.raise (show 5 ≤ 18 by decide) (show 1 ≤ 1 by decide) f
  have := p.boost 16 0 f
  have := p.boostUp 17 0 f
  have := p.boost 18 1 f
  have := p.boostUp 19 1 f
  have := p.boost 20 2 f
  have := p.minAmp 16 0 f
  have ma := m.low
  have mb := m.high
  have mc := m.lift
  have md := m.down
  have me : s.active.size ≤ (s.raw.fronts.union s.active).size :=
    card_mono (fun _ m => (mem_union ..).mpr (.inr m))
  have := union_spill s
  cases x; cases y
  simp only [Nat.reduceAdd] at *
  have pay : s.raw.high.size ≤ amp H 21 2 f+14 := by omega
  cases z : s.site.mature with
  | false =>
    have a₀ := v.own.cold z
    exact ⟨Duo.Marks.Tiny.light a₀.2.2 _ _ _, Nat.le_trans a₀.1 (Nat.le_add_left ..),pay⟩
  | true =>
    have := hot z
    have := amp_inc H h 17 0 f
    have := amp_inc H h 19 1 f
    exact ⟨⟨by omega,by omega⟩,by omega,pay⟩

theorem Account.linear (p : Large H) (top : s.site.base.fund P ≤ amp H 19 1 f+6+11*s.active.size)
    (act : s.active.size ≤ amp H 18 1 f+1) (birth : f=0 → u=0)
    (before : a+c ≤ h*amp H 22 1 f)
    (m : Account P b s (amp H 5 1 f) (amp H 5 0 f) a c u) :
    u ≤ (h+1)*amp H 22 1 f := by
  by_cases n : f=0
  · rw [birth n]; exact Nat.zero_le _
  have g := m.sum
  have := p.raise (show 5 ≤ 18 by decide) (show 1 ≤ 1 by decide) f
  have := p.raise (show 18 ≤ 19 by decide) (show 1 ≤ 1 by decide) f
  have := p.minAmp 19 1 f
  have := p.boost 19 1 f
  have := p.raise (show 20 ≤ 21 by decide) (show 1 ≤ 1 by decide) f
  have := p.boost 21 1 f
  have := amp_inc H h 22 1 f
  have q : s.anchor P ≤ s.active.size := transmit_size ..
  simp only [Nat.reduceAdd] at *
  split at g <;> omega

end Station
end Two
