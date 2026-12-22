module

public import RangeMode.ClipCut

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

namespace Panel

theorem base_eq {z : Panel} {S : Mask} {j x : Nat} (hx : x ∈ z.members S j) :
    z.base S j = (x/z.q.n)*z.q.n := by
  have hh : (z.members S j).headD 0 ∈ z.members S j := by
    cases he : z.members S j with
    | nil => simp [he] at hx
    | cons u xs => simp
  rw [base,(same ((belongs.mp hh).2.2.trans (belongs.mp hx).2.2.symm)).1]

theorem base_small (z : Panel) (S : Mask) (j : Nat) : z.base S j < z.H := by
  have ht : (z.members S j).headD 0 < z.H := by
    cases he : z.members S j with
    | nil => exact z.hp
    | cons u xs =>
      exact (belongs.mp (show u ∈ z.members S j by simp [he])).1
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) ht

theorem above {z : Panel} {S : Mask} {j x : Nat} (hx : x ∈ z.members S j) :
    z.base S j ≤ x := by
  rw [base_eq hx]; exact Nat.div_mul_le_self ..

theorem width (z : Panel) (S : Mask) (j : Nat) : (z.offsets S j).length ≤ z.q.a := by
  rw [offsets,List.length_map]; exact z.amount S j

theorem offsets_ok (z : Panel) (S : Mask) (j : Nat) :
    Sift.Range z.q.n (z.offsets S j) := by
  have hh : (z.members S j).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro i l hi hl hil
    simp only [offsets,List.length_map] at hi hl
    have hh' := List.pairwise_iff_getElem.mp hh _ _ hi hl hil
    have h := above (List.getElem_mem hi)
    simp only [offsets,List.getElem_map]
    omega
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  rw [base_eq hx]
  have := Nat.div_add_mod' x z.q.n
  have := Nat.mod_lt x z.qp
  omega

theorem encode_lt (z : Panel) (S : Mask) (j : Nat) : z.encode S j < z.codes :=
  pair_lt (z.base_small S j) (Sift.Format.code_lt (z.width S j))

theorem keys_eq (z : Panel) (S : Mask) (j : Nat) :
    z.keys (z.encode S j) = z.members S j := by
  have hh := Sift.Format.code_lt (z.width S j)
  rw [keys,encode,pair_fst hh,pair_snd hh,Sift.Format.decode (z.width S j)
    (z.offsets_ok S j),offsets,List.map_map]
  conv => rhs; rw [← List.map_id (l := z.members S j)]
  apply List.map_congr_left
  intro v hv
  exact Nat.add_sub_of_le (above hv)

end Panel

end RangeMode.Clip
