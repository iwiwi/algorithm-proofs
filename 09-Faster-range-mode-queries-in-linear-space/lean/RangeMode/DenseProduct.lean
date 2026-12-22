module

public import RangeMode.DenseClass

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

def charge := 8192
def area (a : Ref.Core) := classes a*(a.b.groups*a.b.P.body)
def products (a : Ref.Core) (P : Prefixes) :=
  let x := describe a P
  pack (a.b.groups*a.b.P.body) fun c =>
    pack a.b.P.body fun d => a.b.P.build (L a P x c) (R a P x c d)

def probe (a : Ref.Core) (P : Prefixes) (x : Fields) (m : Mem) (i j c d : Nat) :=
  let u := view m (c*(a.b.groups*a.b.P.body))
  a.b.P.query charge (L a P x c) (R a P x c d) (view u (d*a.b.P.body)) i j

theorem probe_ok {a : Ref.Core} {P : Prefixes} {x : Fields} {m : Mem} {i j c d : Nat}
    (h : Accurate a P x) (hm : Agrees (area a) m (products a P))
    (hi : i < a.b.Q) (hj : j < a.b.Q) (hc : c < classes a) (hd : d < a.b.groups) :
    0 < (probe a P x m i j c d).val.toNat ↔ ∃ k < a.b.p.D, matchAt a P c d i j k := by
  dsimp only [products,area] at hm
  have h₁ := pack_at (pack_at hm hc) hd
  have hn : a.b.P.n = a.b.Q := a.b.hn
  have hw : a.b.P.w = a.b.Q := a.b.hw
  have he := Bulk.Product.query_eq (U := L a P x c) (V := R a P x c d)
    (by
      intro r hr k hk
      rw [hn] at hr
      rw [a.b.hd] at hk
      rw [L,matrix,left,h.tag _ (Frame.anchor_lt hr) _ hk]; rfl)
    (by
      intro r hr k hk
      rw [hw] at hr
      rw [a.b.hd] at hk
      rw [R,matrix,right,h.position _ (col_lt hc) _ (Frame.anchor_lt hr) _ hk]; rfl)
    h₁ (i := i) (j := j) (by rwa [hn]) (by rwa [hw]) charge
  dsimp only [probe]
  rw [he,a.b.hd,L,R,matched]; rfl

def value (a : Ref.Core) (P : Prefixes) (x : Fields) (m : Mem) (i j c d : Nat) :=
  if 0 < (probe a P x m i j c d).val.toNat then d+1 else 0
def group (a : Ref.Core) (P : Prefixes) (x : Fields) (m : Mem) (i j c : Nat) :=
  Directory.champion (value a P x m i j c) a.b.groups

theorem group_ok {a : Ref.Core} {P : Prefixes} {x : Fields} {m : Mem} {i j c d : Nat}
    (h : Accurate a P x) (hm : Agrees (area a) m (products a P))
    (hi : i < a.b.Q) (hj : j < a.b.Q) (hc : c < classes a) (hd : d < a.b.groups)
    (ht : ∃ k < a.b.p.D, matchAt a P c d i j k) :
    let u := group a P x m i j c
    d ≤ u ∧ u < a.b.groups ∧ ∃ k < a.b.p.D, matchAt a P c u i j k := by
  let u := group a P x m i j c
  obtain ⟨hu,hv⟩ := Directory.champion_spec (gp a) (value a P x m i j c)
  have hs : value a P x m i j c d ≤ value a P x m i j c u := hv _ hd
  have ht' := (probe_ok h hm hi hj hc hd).mpr ht
  rw [value,ite_eq_left ht',value] at hs
  split at hs
  · rename_i he; exact ⟨by omega,hu,(probe_ok h hm hi hj hc hu).mp he⟩
  · omega

end RangeMode.Dense
