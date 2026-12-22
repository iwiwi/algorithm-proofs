module

public import RangeMode.TwinResult

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

/-- A compact third list addresses a panel of precomputed replies.
p is the stream format, q the format of one filter descriptor. -/
structure Panel where
  p : Sift.Format
  q : Sift.Format
  H : Nat
  n : Nat
  hp : 0 < H

namespace Panel

def t (z : Panel) := z.p.t
def U (z : Panel) := z.n*z.p.n
def group (z : Panel) (S : Mask) (v : Nat) := v/z.q.n + weight v S/z.q.a
def count (z : Panel) (S : Mask) := z.group S z.H + 1
def inGroup (z : Panel) (S : Mask) (j : Nat) : Mask :=
  fun v => S v && decide (z.group S v = j)
def members (z : Panel) (S : Mask) (j : Nat) :=
  (List.range z.H).filter (z.inGroup S j)
def base (z : Panel) (S : Mask) (j : Nat) :=
  ((z.members S j).headD 0/z.q.n)*z.q.n
def offsets (z : Panel) (S : Mask) (j : Nat) :=
  (z.members S j).map fun v => v-z.base S j
def encode (z : Panel) (S : Mask) (j : Nat) :=
  pair z.q.size (z.base S j) (z.q.code (z.offsets S j))
def keys (z : Panel) (c : Nat) :=
  (z.q.read (c%z.q.size)).map fun v => c/z.q.size+v
def codes (z : Panel) := z.H*z.q.size

theorem tp (z : Panel) : 0 < z.t := z.p.ht
theorem np (z : Panel) : 0 < z.p.n := Nat.mul_pos z.p.ht z.p.hb
theorem qp (z : Panel) : 0 < z.q.n := Nat.mul_pos z.q.ht z.q.hb

theorem mono (z : Panel) (S : Mask) {x y : Nat} (h : x ≤ y) :
    z.group S x ≤ z.group S y :=
  Nat.add_le_add (Nat.div_le_div_right h) (Nat.div_le_div_right (weight_mono S h))

theorem group_lt (z : Panel) (S : Mask) {x : Nat} (hx : x < z.H) :
    z.group S x < z.count S := Nat.lt_succ_of_le (z.mono S (Nat.le_of_lt hx))

theorem same {z : Panel} {S : Mask} {x y : Nat} (he : z.group S x = z.group S y) :
    x/z.q.n = y/z.q.n ∧ weight x S / z.q.a = weight y S / z.q.a := by
  have h (i j : Nat) (hl : i ≤ j) (hh : z.group S i = z.group S j) :
      i/z.q.n = j/z.q.n ∧ weight i S/z.q.a = weight j S/z.q.a := by
    have := Nat.div_le_div_right (c := z.q.n) hl
    have := Nat.div_le_div_right (c := z.q.a) (weight_mono S hl)
    unfold group at hh; omega
  rcases Nat.le_total x y with hl | hl
  · exact h x y hl he
  · obtain ⟨h₁,h₂⟩ := h y x hl he.symm
    exact ⟨h₁.symm,h₂.symm⟩

theorem belongs {z : Panel} {S : Mask} {j x : Nat} :
    x ∈ z.members S j ↔ x < z.H ∧ S x ∧ z.group S x = j := by
  simp [members,inGroup]

theorem amount (z : Panel) (S : Mask) (j : Nat) :
    (z.members S j).length ≤ z.q.a := by
  rw [members,Sift.list_count]
  apply Nat.le_trans _ (Subset.weight_bound z.q.a (fun _ => true))
  apply Meet.count_image (fun i => weight i S % z.q.a)
  · exact fun _ _ _ => ⟨Nat.mod_lt _ z.q.ha,rfl⟩
  intro x _ y _ hx hy he
  simp [inGroup] at hx hy
  have hh := (same (hx.2.trans hy.2.symm)).2
  have hm := Nat.div_add_mod' (weight x S) z.q.a
  rw [hh,he,Nat.div_add_mod'] at hm
  by_cases h : x < y
  · have := weight_strict h hx.1; omega
  by_cases h' : y < x
  · have := weight_strict h' hy.1; omega
  omega

end Panel

end RangeMode.Clip
