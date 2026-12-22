module

public import RangeMode.ClipMean

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Tile

theorem marked_le (p : Tile) (f : Items) (s : Nat) :
    weight p.H (p.mask f s) ≤ f.n := by
  let E (u : Nat) (k : Nat) := decide (p.q.val s f.token p.d k = u)
  let j (u : Nat) := Directory.champion (fun k => bit (E u k)) f.n
  have hv (u : Nat) (h : p.mask f s u) : j u < f.n ∧ p.q.val s f.token p.d (j u) = u := by
    obtain ⟨k,hk,he⟩ := (f.exists_iff _).mp h
    obtain ⟨hj,hh⟩ := Directory.champion_spec (Nat.zero_lt_of_lt hk) (fun k => bit (E u k))
    have ht : bit (E u k) ≤ bit (E u (j u)) := hh k hk
    change E u k = true at he
    rw [bit_eq he] at ht
    refine ⟨hj,?_⟩
    exact Classical.byContradiction (fun h' => by simp [bit,E,h'] at ht)
  apply Nat.le_trans _ (Subset.weight_bound f.n (fun _ => true))
  apply Meet.count_image j
  · exact fun u _ h => ⟨(hv u h).1,rfl⟩
  intro u _ v _ hu hh h
  have ht := (hv u hu).2
  rw [h,(hv v hh).2] at ht
  exact ht.symm

theorem range_size (p : Tile) :
    p.H/p.box.q.n*p.t ≤ p.q.m := by
  have ht : p.t*2^(2*p.d) ≤ p.box.q.n := by
    change p.t*_ ≤ p.t*(4*2^p.d*2^(2*p.d))
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide)
      (Nat.pow_pos (by decide))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := 2*p.d))
  rw [Nat.mul_assoc,← p.sizeH]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (Nat.div_mul_le_self ..)

theorem count_size (p : Tile) (f : Items) (s : Nat) :
    p.box.count (p.mask f s)*p.t ≤ p.q.m+zeta p.d*f.n+p.t := by
  have he : weight p.H (p.mask f s)/p.box.q.a*p.t ≤ zeta p.d*f.n := by
    have h : p.box.q.a*zeta p.d = p.t := p.lanes (Nat.le_of_lt p.before)
    conv => lhs; rhs; rw [← h]
    rw [← Nat.mul_assoc,Nat.mul_comm _ (zeta p.d)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.div_mul_le_self ..) (p.marked_le f s))
  rw [Panel.count,Nat.succ_mul,Panel.group,Nat.add_mul]
  exact Nat.add_le_add_right (Nat.add_le_add p.range_size he) _

theorem base (p : Tile) (l r f : Items) (s : Nat) :
    p.scale*p.baseCost f s ≤ 3*p.mass l r f := by
  have hh : 2+p.steps ≤ p.t := by
    have := p.tall; have := p.large; unfold steps Shape.depth; omega
  have ht := Nat.mul_le_mul_right p.t hh
  rw [Nat.add_mul] at ht
  have hj : p.scale*(p.n p.d*p.t) = 2*p.m := by
    rw [← Nat.mul_assoc,Nat.mul_comm p.scale]
    exact p.nm (Nat.le_of_lt p.before)
  have hu := Nat.mul_le_mul_left p.scale (p.count_size f s)
  have hl := Nat.mul_le_mul_left p.scale ht
  simp only [baseCost,mass,Nat.add_mul,Nat.one_mul,Nat.mul_add p.scale,hj] at *
  rw [Nat.mul_left_comm p.scale 2] at hl
  omega

theorem mean {p : Tile} {l r f : Items} (h : p.Fits l r f) :
    p.scale*total p.seeds (p.bill l r f) ≤ p.seeds*(147*p.mass l r f) := by
  have hu := mean_stream h
  have hv := final_mean h
  have hb := total_bound (n := p.seeds) (fun s _ => p.base l r f s)
  rw [total_scale,Nat.mul_left_comm p.seeds 3] at hb
  rw [Nat.mul_left_comm p.seeds 120] at hu
  rw [Nat.mul_left_comm p.seeds 24] at hv
  unfold bill
  simp only [total_add,total_scale,Nat.mul_add p.scale]
  rw [Nat.mul_left_comm p.seeds 147]; omega

end Tile

end RangeMode.Clip
