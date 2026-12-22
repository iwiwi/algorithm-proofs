module

public import RangeMode.AgModVal

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Ladder

theorem zeta_le {p : Meet.Shape} {i : Nat} (hi : i≤p.depth) : zeta i≤p.t :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<p.a i from Nat.pow_pos (by decide)))
    (Nat.le_of_eq (p.lanes hi))

theorem quote_size {p : Meet.Shape} {l : Items} (hl : l.n≤p.Z) (r : Items) (s : Nat) :
    128*p.t+p.quote l r s≤p.Z^4 := by
  have hz := Nat.le_of_lt p.small
  have hh : p.depth+1≤p.Z := by
    have := p.large; have := p.tall; unfold Meet.Shape.depth; omega
  have hm := p.sizeP
  have h₀ (i : Nat) : p.upper l r s i≤p.Z := by
    cases i with
    | zero => exact hm
    | succ j => exact Nat.le_trans (weight_length ..) hl
  have h₁ (i : Nat) (hi : i<p.depth+1) : p.price l r s i≤4*p.Z^2 := by
    have he := Nat.le_trans (zeta_le (p:=p) (Nat.le_of_lt_succ hi)) hz
    rw [Meet.Shape.price,show 4*p.Z^2=3*p.Z*p.Z+p.Z*p.Z by rw [Nat.pow_two,Nat.mul_assoc]; omega]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (p.num _)) hz)
      (Nat.mul_le_mul he (h₀ _))
  have hd := Nat.le_trans (total_bound h₁) (Nat.mul_le_mul_right _ hh)
  rw [Nat.mul_left_comm,←Nat.pow_succ'] at hd
  have hf : p.t*l.hits r p s p.r≤p.Z^2 :=
    Nat.le_trans (Nat.mul_le_mul hz (Nat.le_trans (weight_length ..) hl))
      (Nat.le_of_eq (Nat.pow_two _).symm)
  have hw : 128≤p.Z := Nat.le_trans (Nat.le_trans (by decide : 128≤2^8)
    (Nat.pow_le_pow_right (by decide) p.large)) hz
  have hu : 128*p.t≤p.Z^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hw hz
  have hq := p.bigger (by decide : 2≤3)
  have hs : p.Z≤p.Z^3 := Nat.le_self_pow (by decide) _
  have := Nat.mul_le_mul_left (p.Z^3) p.wide
  change total (p.depth+1) _ ≤ 4*p.Z^3 at hd
  rw [Nat.pow_succ p.Z 3,Meet.Shape.quote]
  unfold Meet.Shape.P at hm; omega

theorem meet_quote {a : Band.Params} {l : Items} (h : a.bins.small l) (r : Items) (s : Nat) :
    a.bins.quote l r s≤a.Z^4 := by
  rw [←a.binsZ]
  exact quote_size (p:=a.bins.shape l r) (Nat.le_trans h.1 (Nat.le_of_lt
    (show a.bins.width<a.bins.Z by rw [a.binsZ]; exact bin_width _))) r s

end RangeMode.AG
