import RangeMode.SubsetLane

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

namespace Shape

theorem item_at {p : Shape} {S : Mask} {r x : Nat}
    (hx : x < p.a) (_hg : p.group S r < p.b)
    (hi : p.item S (p.group S r) (p.offset S r) x < p.n) :
    let z := pair p.n (p.group S r) (p.item S (p.group S r) (p.offset S r) x)
    S z ∧ p.place S z = pair p.t r x := by
  let g := p.group S r
  let v := p.item S g (p.offset S r) x
  have hn := nth_in hi
  have hu : p.rank S (pair p.n g v) = pair p.a (p.offset S r) x := by
    rw [rank,pair_fst hi,pair_snd hi]; exact hn.2.2
  refine ⟨hn.2.1,?_⟩
  change p.place S (pair p.n g v) = _
  rw [place,hu,pair_fst hi,pair_fst hx,pair_snd hx,offset]
  have he := p.group_floor S r
  rw [show p.start S g + (r-p.start S (p.group S r)) = r from Nat.add_sub_of_le he]

theorem place_back {p : Shape} {S : Mask} {k : Nat} (h : p.laneID S k < p.U) :
    S (p.laneID S k) ∧ p.place S (p.laneID S k) = k := by
  have e := Rule.pair_eta p.t k
  rw [← e,at_lane S _ (Nat.mod_lt k p.ht)] at h ⊢
  have hh : p.U ≤ p.pad := p.room
  split at h
  · rename_i hx
    rw [if_pos hx]
    unfold join at h ⊢
    split at h
    · rename_i hg
      rw [if_pos hg]
      exact item_at hx hg.1 hg.2
    · omega
  · unfold join at h
    simp only [Nat.lt_irrefl,and_false,if_false] at h; omega

def back (p : Shape) (S : Mask) (x : Nat) :=
  if x < p.U then (if S x then p.place S x else p.D)
  else if p.pad ≤ x ∧ x-p.pad < p.D then
    (if p.key S (x-p.pad) = x then x-p.pad else p.D)
  else p.D

theorem back_key {p : Shape} {S : Mask} {k : Nat} (hk : k < p.D) :
    p.back S (p.key S k) = k := by
  have hu : p.U ≤ p.pad := p.room
  by_cases h : p.laneID S k < p.U
  · obtain ⟨hs,he⟩ := place_back h
    have hx : p.key S k = p.laneID S k := if_pos h
    rw [hx,back,if_pos h,if_pos hs,he]
  · have hx : p.key S k = p.pad+k := if_neg h
    rw [hx,back,if_neg (by omega),Nat.add_sub_cancel_left,if_pos ⟨by omega,hk⟩,if_pos hx]

theorem key_back {p : Shape} {S : Mask} {x : Nat} (h : p.Fits S) (hx : p.back S x < p.D) :
    p.key S (p.back S x) = x := by
  unfold back at hx ⊢
  split at hx
  · rename_i hv
    split at hx
    · rename_i hs
      have hu := (place_spec h hv hs).2
      rw [if_pos hv,if_pos hs,key,hu,if_pos hv]
    · omega
  · rename_i hv
    split at hx
    · rename_i hs
      split at hx
      · rename_i he
        rw [if_neg hv,if_pos hs,if_pos he,he]
      · omega
    · omega

def menu (p : Shape) (S : Mask) : Gate.Menu := ⟨p.key S,p.back S⟩

theorem good {p : Shape} {S : Mask} (h : p.Fits S) {Q : Nat} (hq : p.pad+p.D ≤ Q) :
    Gate.Good p.D Q (p.menu S) :=
  ⟨fun _ hk => Nat.lt_of_lt_of_le (key_range hk S) hq,fun _ hk => back_key hk,
    fun _ _ hx => key_back h hx⟩

theorem included {p : Shape} {S : Mask} {x : Nat}
    (h : p.Fits S) (hx : x < p.U) (hs : S x) : ∃ k < p.D, (p.menu S).key k = x := by
  obtain ⟨ha,he⟩ := place_spec h hx hs
  refine ⟨_,ha,?_⟩
  change p.key S (p.place S x) = x
  rw [key,he,if_pos hx]

end Shape

end RangeMode.Subset
