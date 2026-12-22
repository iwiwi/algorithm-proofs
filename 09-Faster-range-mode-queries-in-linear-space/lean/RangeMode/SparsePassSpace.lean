module

public import RangeMode.SparsePassTables

@[expose] public section

namespace RangeMode.SparsePass
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Band

def area (s : Band) (k : Nat) := s.a.b.p.G*s.a.b.Q*s.Z^k

theorem qp (s : Band) : 0 < s.a.b.Q := Nat.mul_pos s.a.gp s.a.b.hm
theorem grid (s : Band) : s.a.b.p.G ≤ s.a.b.Q := Nat.le_mul_of_pos_right _ s.a.b.hm
theorem area_pos (s : Band) (k : Nat) : s.Z^k ≤ s.area k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos s.a.gp s.qp)
theorem lift (s : Band) (k : Nat) : s.area k*s.Z = s.area (k+1) := by
  rw [area,area,Nat.pow_succ,Nat.mul_assoc]
theorem mono (s : Band) {i j : Nat} (h : i ≤ j) : s.area i ≤ s.area j :=
  Nat.mul_le_mul_left _ (s.exponent h)

theorem count_le {s : Band} {i : Nat} (hd : s.a.b.p.D ≤ s.a.b.Q) (hi : i ≤ s.rounds) :
    s.n i ≤ s.a.b.Q := by
  have he := Nat.mul_pos (s.shape i).ht (s.shape i).hb
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ he)
    (Nat.le_trans (Nat.le_of_eq (s.span_size hi)) (Nat.le_trans s.Ul hd))

theorem cached {s : Band} {i : Nat} (hd : s.a.b.p.D ≤ s.a.b.Q) (hi : i ≤ s.rounds) :
    s.cache i ≤ s.area 9 := by
  have hc : s.contexts = s.a.b.p.G*s.Z^4 := by
    have he : s.seeds = s.Z^2 := by
      change 2^(2*s.t)=(2^s.t)^2
      rw [Nat.mul_comm 2,Nat.pow_mul]
    rw [contexts,he,Nat.pow_succ s.Z 3,Nat.pow_succ s.Z 2]; ac_rfl
  rw [cache,hc,length]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (count_le hd hi) (descriptors hi)))
  rw [area,Nat.pow_add s.Z 4 5]; exact Nat.le_of_eq (by ac_rfl)

theorem one_space {s : Band} {i : Nat} (hd : s.a.b.p.D ≤ s.a.b.Q) (hi : i < s.rounds) :
    s.space i ≤ 3*s.area 21 := by
  have ht := Nat.le_trans (transition hi) (s.area_pos _)
  have hc := Nat.le_trans (cached hd (Nat.le_of_lt hi)) (s.mono (by decide : 9 ≤ 21))
  unfold space; omega

theorem total_space {s : Band} (hd : s.a.b.p.D ≤ s.a.b.Q) : s.parts ≤ 4*s.area 22 := by
  have hh := Nat.le_trans (total_bound (fun i hi => one_space hd hi))
    (Nat.mul_le_mul_right _ s.stage_length)
  rw [Nat.mul_comm s.Z,Nat.mul_assoc 3,s.lift] at hh
  have hz : s.Z ≤ s.area 22 := by
    simpa using Nat.le_trans (s.exponent (by decide : 1 ≤ 22)) (s.area_pos _)
  have := s.stage_length
  change total s.rounds s.space ≤ 3*s.area 22 at hh
  unfold parts storage; omega

theorem headers (s : Band) : s.directory ≤ 8*s.area 1 := by
  have hh : 4*s.width ≤ 8*s.Z := by
    have := s.stage_length; have := s.wide; unfold width; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul s.grid hh))
  rw [area,Nat.pow_one]; exact Nat.le_of_eq (by ac_rfl)

theorem words_le {s : Band} (hd : s.a.b.p.D ≤ s.a.b.Q) : s.words ≤ s.area 23 := by
  have ht : (s.shape s.rounds).cells ≤ s.Z^6 := by
    rw [Sift.Format.cells,Nat.pow_succ s.Z 5]
    exact Nat.mul_le_mul (descriptors (Nat.le_refl _)) (s.small_length _)
  have ha := Nat.le_trans ht (Nat.le_trans (s.exponent (by decide : 6 ≤ 22)) (s.area_pos _))
  have hb := Nat.le_trans s.headers (Nat.mul_le_mul_left _ (s.mono (by decide : 1 ≤ 22)))
  have hc := total_space hd
  have hh := Nat.mul_le_mul_left (s.area 22) s.wide
  rw [s.lift] at hh
  change s.area 22*16 ≤ s.area 23 at hh
  unfold words; omega

end Band

end RangeMode.SparsePass
