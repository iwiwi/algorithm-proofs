module

public import Diameter.BisectPiece

@[expose] public section

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece Growth

variable {X Y : Type} {G : Layout X Y} {k r L : Nat} {u v w : Patch G} {b : Bool}

structure Scale (r L : Nat) : Prop where
  big : 8192 ≤ L
  fits : L ≤ Layout.side r

theorem logmono {i j : Nat} (e : i ≤ j) : i.log2 ≤ j.log2 := by
  by_cases zero : i = 0
  · simp [zero]
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le zero) e)

theorem side_mono {i j : Nat} (e : i ≤ j) : Layout.side i ≤ Layout.side j :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.add_le_add_right
    (logmono e) _))

theorem Scale.positive (s : Scale r L) : 12 ≤ r := by
  have hi := (Layout.side_bounds r).2.2
  have lo := Nat.mul_self_le_mul_self (Nat.le_trans s.big s.fits)
  omega

theorem jump_cost (u : Patch G) : u.p.jump+1 ≤ 43*Layout.side u.p.h := by
  have := (Layout.side_bounds u.p.h).1
  unfold Piece.jump Layout.Region.sepCost
  omega

theorem size_progress (s : Scale r L) (test : r < u.p.h) (a : Reduced false u v) :
    24*v.p.h ≤ 23*u.p.h := by
  have b := Nat.le_trans (Nat.le_trans s.big s.fits) (side_mono (Nat.le_of_lt test))
  have sq := (Layout.side_bounds u.p.h).2.2
  have t : 8192*Layout.side u.p.h ≤ Layout.side u.p.h*Layout.side u.p.h :=
    Nat.mul_le_mul_right _ b
  have := jump_cost u
  change 12*v.p.h ≤ 11*u.p.h+12+12*u.p.jump at a
  omega

theorem mark_progress (s : Scale r L) (test : u.p.h ≤ r)
    (bad : L*Layout.side r < u.p.marks) (a : Reduced true u v) :
    24*v.p.marks ≤ 23*u.p.marks := by
  have lo := Nat.mul_le_mul_right (Layout.side r) s.big
  have := side_mono test
  have := jump_cost u
  change 12*v.p.marks ≤ 11*u.p.marks+12+12*u.p.jump at a
  omega

inductive Turn (r L : Nat) (u : Patch G) : Option (Patch G × Patch G) → Prop
  | done : Ready r L u → Turn r L u none
  | size {v w : Patch G} : Common u v w → r < u.p.h →
      24*v.p.h ≤ 23*u.p.h → 24*w.p.h ≤ 23*u.p.h → Turn r L u (some (v,w))
  | ports {v w : Patch G} : Common u v w → u.p.h ≤ r → L*Layout.side r < u.p.marks →
      24*v.p.marks ≤ 23*u.p.marks → 24*w.p.marks ≤ 23*u.p.marks →
      Turn r L u (some (v,w))

theorem step_spec (s : Scale r L) (room : 7*u.p.h+2 < 2^k) :
    Turn r L u (step r L k u).out ∧ (step r L k u).work ≤ base k ^ 70 * u.p.h := by
  have pos := positive u
  have size := s.positive
  rw [step]
  split
  next test =>
    have big : 12 ≤ u.p.load (Decor.mode false) := by change 12 ≤ u.p.h; omega
    obtain ⟨e,p⟩ := divide_eq room big
    obtain ⟨a,l,t,_⟩ := split_spec room big
    rw [Meter.add_out,Meter.add_work,e]
    exact ⟨.size a test (size_progress s test l) (size_progress s test t),
      expand (Linear.sum (Linear.const pos (Scalar.lit (by decide)))
        (show Linear k u.p.h _ 67 from p)) (by decide)⟩
  next test =>
    have h := Nat.le_of_not_lt test
    have f : Linear k u.p.h (u.load.work+k+4) 7 := by
      change Linear k u.p.h (4*u.p.h+1+k+4) 7
      apply expand
      · linear_count
      decide
    split
    next bad =>
      rw [u.measure] at bad
      have big : 12 ≤ u.p.load (Decor.mode true) := by
        have := s.big
        have := Nat.le_mul_of_pos_right L (Layout.side_bounds r).1
        change 12 ≤ u.p.marks
        omega
      obtain ⟨e,p⟩ := divide_eq room big
      obtain ⟨a,l,t,_⟩ := split_spec room big
      rw [Meter.add_out,Meter.add_work,e]
      exact ⟨.ports a h bad (mark_progress s h bad l) (mark_progress s h bad t),
        expand (Linear.sum f (show Linear k u.p.h _ 67 from p)) (by decide)⟩
    next ok =>
      rw [u.measure] at ok
      exact ⟨.done ⟨h,Nat.le_of_not_lt ok⟩,expand f (by decide)⟩

end Diameter.Carve
