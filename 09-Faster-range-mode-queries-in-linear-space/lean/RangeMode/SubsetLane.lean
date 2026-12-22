module

public import RangeMode.SubsetChunk

@[expose] public section

namespace RangeMode.Subset
open Probe Packed Thin Digits Deep

namespace Shape

def join (p : Shape) (g x : Nat) :=
  if g < p.b ∧ x < p.n then pair p.n g x else p.pad
def token (p : Shape) (v x : Nat) :=
  p.join (v/p.patterns) (p.unpack (v%p.patterns) x)
def laneID (p : Shape) (S : Mask) (k : Nat) := p.token (p.desc S (k/p.t)) (k%p.t)
def key (p : Shape) (S : Mask) (k : Nat) :=
  let z := p.laneID S k
  if z < p.U then z else p.pad+k

theorem join_range (p : Shape) (g x : Nat) : p.join g x < p.U ∨ p.join g x = p.pad := by
  unfold join; split
  · rename_i hx; exact Or.inl (pair_lt hx.1 hx.2)
  · exact Or.inr rfl

theorem lane_range (p : Shape) (S : Mask) (k : Nat) :
    p.laneID S k < p.U ∨ p.laneID S k = p.pad := p.join_range _ _

theorem key_range {p : Shape} {k : Nat} (hk : k < p.D) (S : Mask) :
    p.key S k < p.pad+p.D := by
  have : p.U ≤ p.pad := p.room
  simp only [key]; split <;> omega

theorem at_lane {p : Shape} {x : Nat} (S : Mask) (r : Nat) (hx : x < p.t) :
    p.laneID S (pair p.t r x) =
      p.join (p.group S r) (if x < p.a then p.item S (p.group S r) (p.offset S r) x else p.n) := by
  rw [laneID,pair_fst hx,pair_snd hx,token,desc,pair_fst (p.pattern_lt S _ _),pair_snd (p.pattern_lt S _ _)]
  split
  · rename_i hh; rw [unpack_at _ _ _ hh]
  · rename_i hh; rw [unpack,ite_eq_right hh]

def rank (p : Shape) (S : Mask) (x : Nat) := weight (x%p.n) (p.part S (x/p.n))
def place (p : Shape) (S : Mask) (x : Nat) :=
  pair p.t (p.start S (x/p.n) + p.rank S x/p.a) (p.rank S x%p.a)

theorem place_spec {p : Shape} {S : Mask} {x : Nat} (h : p.Fits S)
    (hx : x < p.U) (hs : S x) :
    p.place S x < p.D ∧ p.laneID S (p.place S x) = x := by
  let g := x/p.n
  let a := x%p.n
  let j := p.rank S x
  let r := p.start S g + j/p.a
  have hg : g < p.b := (Nat.div_lt_iff_lt_mul p.np).mpr hx
  have ha : a < p.n := Nat.mod_lt x p.np
  have hv : p.part S g a := by rw [part,show pair p.n g a = x from Rule.pair_eta _ _]; exact hs
  have hj : j < weight p.n (p.part S g) := weight_strict ha hv
  have hw : r < p.start S (g+1) := by
    have : j/p.a ≤ weight p.n (p.part S g)/p.a := Nat.div_le_div_right (Nat.le_of_lt hj)
    rw [next,many]; unfold r; omega
  have hr := Nat.lt_of_lt_of_le hw (Nat.le_trans (p.mono S _ _ hg) h.space)
  have hu := at_group hg (Nat.le_add_right _ _) hw
  have he : p.offset S r = j/p.a := by rw [offset,hu]; exact Nat.add_sub_cancel_left _ _
  have hn : j%p.a < p.a := Nat.mod_lt _ p.ha
  have ht := Nat.lt_of_lt_of_le hn p.slots
  refine ⟨pair_lt hr ht,?_⟩
  change p.laneID S (pair p.t r (j%p.a)) = _
  rw [at_lane S r ht,ite_eq_left hn,he,hu,item,Rule.pair_eta]
  change p.join g (nth p.n (p.part S g) (weight a (p.part S g))) = _
  rw [nth_at ha hv,join,ite_eq_left ⟨hg,ha⟩]
  exact Rule.pair_eta _ _

end Shape

end RangeMode.Subset
