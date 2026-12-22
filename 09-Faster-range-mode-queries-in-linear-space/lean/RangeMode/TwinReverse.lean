module

public import RangeMode.SweepBatch

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

theorem opposite {z : Zone} {P : Prefixes} {g h b k : Nat}
    (hn : z.flip = true) (hp : z.a.b.Monotone P) (hk : k < z.d)
    (ha : z.a.b.active P g k) (ha' : z.a.free P g k)
    (hb : z.a.b.active P h k) (hg : b ≤ h)
    (he : (z.a.graph P).edge g h k)
    (hf : (z.a.free P b k && (z.a.graph P).edge b h k) = false) :
    z.v P h b k < z.v P h g k := by
  have hd := Nat.lt_of_lt_of_le hk z.within
  obtain ⟨r,hr,ht⟩ := (z.a.edge_iff ..).mp he
  rw [Ref.Core.cut] at ht
  simp only [Zone.v,Zone.y,Zone.pivot,Zone.left,Zone.right,hn,ite_true,ha,ha',Bool.true_and]
  split
  · rename_i hx
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hx
    have hm : z.a.b.quotient P b k ≤ z.a.b.quotient P h k :=
      Nat.div_le_div_right (hp.mono k hd _ _ (Nat.mul_le_mul_right _ hg))
    have hc : z.a.b.coarse P b h k ≤ z.a.b.center P b h :=
      (Directory.champion_spec z.a.dp _).2 k hd
    rw [Frame.coarse,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hx,hb⟩)] at hc
    apply Int.lt_of_not_ge; intro hw
    rw [hy,Bool.true_and] at hf
    apply Bool.eq_false_iff.mp hf
    apply (z.a.edge_iff ..).mpr
    refine ⟨z.a.b.center P b h - (z.a.b.quotient P h k-z.a.b.quotient P b k),by omega,?_⟩
    rw [Ref.Core.cut]; omega
  · have hx : z.a.b.quotient P h k < 2^z.a.b.p.l :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hp.bound k hd _)
    omega

theorem reverse_hit {z : Zone} {P : Prefixes} {l g h k : Nat}
    (hn : z.flip = true) (hp : z.a.b.Monotone P) (hk : k < z.d)
    (ha : z.a.b.active P g k) (hb : z.a.b.active P h k)
    (he : (z.a.graph P).edge g h k) (hf : z.a.free P g k) :
    z.patch P l h k = true ∨ z.lookup P l g (z.code P l h g) k = true := by
  by_cases hm : z.patch P l h k = true
  · exact Or.inl hm
  right
  apply (z.lookup_iff ..).mpr
  refine ⟨hk,?_⟩
  intro i hi hu
  have hv := Zone.ok_col hu
  have hg : z.selectedRef P l h i ≤ h := by
    simpa [Zone.left,Zone.right,hn] using! of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  apply pass hk
  apply (z.iff_diff ..).mp
  apply opposite hn hp hk ha hf hb hg he
  apply Bool.eq_false_iff.mpr
  intro ht
  apply hm
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,
    by simp [Zone.touched,hu,ht,Zone.left,Zone.right,hn]⟩

end RangeMode.Twin
