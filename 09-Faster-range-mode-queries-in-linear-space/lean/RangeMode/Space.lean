module

public import RangeMode.Schedule

@[expose] public section

/-! Space in words, including stored keys, dense prefix tables,
threshold witnesses, padded exception directories, terminal factors,
full entries, the product family and stride headers. -/
namespace RangeMode.Plan
open Rule Thin Shape

theorem fitsPower {p : Plan} (h : p.ThinEnough) {u : Nat} (hu : u ≤ 100*p.k) :
    p.d^u ≤ p.N := by
  rw [d, N, ← Nat.pow_mul, Nat.mul_comm p.b]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.mul_le_mul_right _ hu) h)

theorem switched_bound {p : Plan} (h : p.ThinEnough) :
    full p.m p.r p.c p.t p.s * p.d^11 ≤ p.N*p.N := by
  have hs := full_bound (Nat.le_of_eq p.ratio) p.r p.c p.t p.s
  rw [rowFull h, colFull h, scalePower, dimPower] at hs
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos p.d_pos : 0 < p.d^5)
  rwa [Nat.mul_assoc, ← Nat.pow_add]

theorem factor_bound {p : Plan} (h : p.ThinEnough) :
    factors p.m p.r p.c p.t p.s * p.d^11 ≤ 2*(p.N*p.N) := by
  have hk := p.k_pos
  have hh : p.r+p.c ≤ p.N+p.N := Nat.add_le_add
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  have hhigh : p.d^(20*p.k)*p.d^11 ≤ p.N := by
    rw [← Nat.pow_add]; exact fitsPower h (by omega)
  calc
    _ ≤ (p.r+p.c) * (privateCount p.m + common p.m)^p.t * p.d^11 :=
      Nat.mul_le_mul_right _ (factors_bound _ _ _ _ _)
    _ ≤ (p.N+p.N) * (p.d^(20*p.k) * p.d^11) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul hh (Nat.mul_le_mul_right _ p.nodePower)
    _ ≤ (p.N+p.N) * p.N := Nat.mul_le_mul_left _ hhigh
    _ = _ := by grind

theorem block_bound {p : Plan} (h : p.ThinEnough) :
    p.shape.block * p.d^11 ≤ 3*(p.N*p.N) := by
  change slots p.m p.r p.c p.t p.s * p.d^11 ≤ _
  rw [breakdown, Nat.add_mul]
  have hf := factor_bound h
  have hs := switched_bound h
  omega

theorem prod_count {p : Plan} (big : p.L+1 ≤ p.d) : p.shape.products ≤ 2*p.d^3 := by
  have hd := p.d_pos
  change p.d*p.L*(p.d+1) ≤ _
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left p.d (by omega : p.L ≤ p.d))
    (by omega : p.d+1 ≤ 2*p.d))
  exact Nat.le_of_eq (by simp only [Nat.pow_succ,Nat.pow_zero]; grind)

theorem prod_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.prodWords * p.d^8 ≤ 6*(p.N*p.N) := by
  have hp := prod_count big
  have hs := block_bound h
  calc
    _ ≤ 2*p.d^3 * p.shape.block * p.d^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = 2 * (p.shape.block * p.d^11) := by
      rw [show (11:Nat) = 3+8 from rfl, Nat.pow_add]; grind
    _ ≤ _ := by omega

theorem ex_eq {p : Plan} (h : p.ThinEnough) :
    p.shape.exlen * p.d^2 = p.L * p.N := by
  change p.d * (p.L * (p.d * p.shape.W)) * p.d^2 = _
  rw [← widthFull h]
  simp only [Nat.pow_succ, Nat.pow_zero]
  grind

theorem ex_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.exlen * p.d ≤ p.N := by
  apply Nat.le_of_mul_le_mul_right _ p.d_pos
  rw [Nat.mul_assoc, ← Nat.pow_two, ex_eq h, Nat.mul_comm p.L]
  exact Nat.mul_le_mul_left _ (by omega)

theorem header_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.headerWords * p.d ≤ 70*p.N := by
  have hk := p.k_pos
  have hu := p.b_lower
  have hn := narrow h
  have ht : p.t+1 ≤ p.d := by unfold t; omega
  have hs : p.s+1 ≤ p.d := by omega
  have he : 1 ≤ p.d^2 := Nat.one_le_pow _ _ p.d_pos
  have hc : (p.t+1)*(p.s+1) ≤ p.d^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht hs
  change (64 + 6*(p.t+1)*(p.s+1))*p.d ≤ _
  rw [Nat.mul_assoc 6]
  calc
    _ ≤ (70*p.d^2)*p.d := Nat.mul_le_mul_right _ (by omega)
    _ = 70*p.d^3 := by rw [Nat.pow_succ p.d 2, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (fitsPower h (by omega))

theorem hit_eq {p : Plan} (h : p.ThinEnough) :
    p.shape.hitWords * p.d = 2*(p.N*p.N) := by
  change p.N * (p.shape.cap + p.shape.cap) * p.d = _
  have hcap := capFull h
  calc
    _ = 2 * (p.N * (p.d * p.shape.cap)) := by grind
    _ = _ := by rw [hcap]

theorem space_bound {p : Plan} (h : p.ThinEnough) (big : p.L+1 ≤ p.d) :
    p.shape.words * p.d ≤ 82*(p.N*p.N) := by
  have hk := p.k_pos
  have hd : p.d*p.d ≤ p.N := by rw [← Nat.pow_two]; exact fitsPower h (by omega)
  have hn := Nat.le_mul_of_pos_left p.N p.N_pos
  have hc : p.shape.countWords * p.d ≤ p.N*p.N := by
    change p.d*p.N*p.d ≤ _
    rw [Nat.mul_comm p.d p.N, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hd
  have hh := hit_eq h
  have hx : p.shape.exWords * p.d ≤ 2*(p.N*p.N) := by
    change p.N * (p.shape.exlen+p.shape.exlen) * p.d ≤ _
    calc
      _ = 2 * (p.N * (p.shape.exlen*p.d)) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ex_bound h big))
  have hp := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 8 ≠ 0) p.d))
    (prod_bound h big)
  have hh' := header_bound h big
  unfold words bodyWords
  simp only [Nat.add_mul]
  change p.shape.headerWords * p.d + (p.d*p.d + _) ≤ _
  omega

theorem space_floor {p : Plan} (h : p.ThinEnough) :
    2*(p.N*p.N) ≤ p.shape.words * p.d := by
  rw [← hit_eq h]
  apply Nat.mul_le_mul_right
  unfold words bodyWords
  omega

end RangeMode.Plan
