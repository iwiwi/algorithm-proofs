module

public import Fast.Scale

@[expose] public section
namespace Fast.Scale

def size (z : ℕ) := 2*(z.sqrt/8)+1
def cost (z : ℕ) := 2^(z+8*((256*z).sqrt+1))

variable {b z y n t : ℕ}

theorem tiny (h : size z < 31) (hn : n ≤ 2^(2*z)) : n*3 ≤ cost z := by
  have hs : z.sqrt+1 ≤ 120 := by unfold size at h; omega
  have hl := Nat.lt_succ_sqrt z
  change z < (z.sqrt+1)*(z.sqrt+1) at hl
  have he : 16*z.sqrt ≤ (256*z).sqrt := by
    apply Nat.le_sqrt.mpr
    nlinarith [Nat.sqrt_le z]
  have hh := Nat.mul_le_mul_right z.sqrt hs
  calc
    _ ≤ 2^(2*z) * 2^2 := Nat.mul_le_mul hn (by decide)
    _ = 2^(2*z+2) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem step_room (hb : 31 ≤ b) (e : b = size z) : 14*(b*b) ≤ z := by
  have k : 4*b ≤ z.sqrt+4 := by unfold size at e; omega
  have h1 := Nat.mul_le_mul (show 4*(b-1) ≤ z.sqrt by omega)
    (show 4*(b-1) ≤ z.sqrt by omega)
  have h2 : b = b-1+1 := by omega
  have hx := h1.trans (Nat.sqrt_le z)
  rw [h2]
  nlinarith [show 30 ≤ b-1 by omega]

theorem drop_root (hb : 31 ≤ b) (e : b = size z) (hy : y+b*b=z) :
    15*b+3+8*((256*y).sqrt+1) ≤ 8*((256*z).sqrt+1) := by
  have hu := Nat.sqrt_le (256*y)
  have hz := Nat.lt_succ_sqrt (256*z)
  have hl : (256*z).sqrt+1 ≤ 64*(b+1) := by
    have h : z.sqrt+1 ≤ 4*(b+1) := by unfold size at e; omega
    have h1 := Nat.lt_succ_sqrt z
    have h2 := Nat.sqrt_le (256*z)
    by_contra! ht
    nlinarith
  have hr : (256*y).sqrt ≤ (256*z).sqrt := Nat.sqrt_le_sqrt (by omega)
  let X := (256*z).sqrt
  let Y := (256*y).sqrt
  have ht : 256*b*b < (X+1-Y)*(X+1+Y) := by
    have h1 : (X+1-Y)+Y=X+1 := by unfold X Y; omega
    rw [show X+1+Y=(X+1-Y)+Y+Y by omega]
    have h2 := congrArg (fun i => i*i) h1
    unfold X Y at *
    nlinarith only [hz,hu,hy,h2]
  have h1 : 2*b ≤ X+3-Y := by
    by_contra! he
    have h2 : X+1+Y ≤ 128*(b+1) := by unfold X Y; omega
    have h3 := Nat.mul_le_mul (show X+1-Y ≤ 2*(b-1) by omega) h2
    have h4 : b=b-1+1 := by omega
    nlinarith [congrArg (fun i => i*i) h4]
  unfold X Y at h1
  omega

theorem reserve_small (hb : 0 < b) : Dom (unit b) (reserve b) 8 := by
  have h := u2 hb
  have l := (Dom.var h).less ((bp b).le.trans (bu hb))
  exact ((((Dom.const h (by decide : 12 ≤ 2^4)).times l).times l).plus
    (Dom.const h (by decide : 2 ≤ 2^1))).more (by decide)

theorem copies_small (hb : 0 < b) : Dom (unit b) (copies b) 6 :=
  (Dom.const (u2 hb) (by decide : 4 ≤ 2^2)).times ((Dom.var (u2 hb)).pow 4)

theorem pad_small (hb : 31 ≤ b) (ht : t < 2*(axes b + aux b)) :
    unit b^12+reserve b*3+1+t*3 ≤ unit b^14 := by
  have e : 0 < b := by omega
  have h := u2 e
  have ha : Dom (unit b) (aux b) 1 := by
    refine (Dom.var h).less (le_trans (Nat.le_succ _) ((aux_fit e).trans ?_))
    rw [unit_eq]
    exact Nat.pow_le_pow_right (by have := b2 e; omega) (by omega)
  have h1 := ((Dom.const h (by decide : 2 ≤ 2^1)).times ((axes_small e).plus ha)).less ht.le
  have h3 := Dom.const h (by decide : 3 ≤ 2^2)
  have hk := (((reserve_small e).times h3).plus (Dom.one h)).plus (h1.times h3)
  rw [Nat.add_assoc _ _ 1, Nat.add_assoc]
  exact ((((Dom.var h).pow 12).plus hk).more (by decide)).le

theorem cost_mono (h : y ≤ z) : cost y ≤ cost z := by
  have := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 256 h)
  unfold cost
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pay (hb : 31 ≤ b) (e : b = size z) (hy : y+b*b=z)
    (ht : t < 2*(axes b + aux b)) :
    step b (cost y) + reserve b*3 + 1 + t*3 ≤ cost z := by
  have hge := step_room hb e
  have h1 : unit b^12 + reserve b*3 + 1 + t*3 ≤ 2^z := by
    apply (pad_small hb ht).trans
    rw [unit,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : cost y+2 ≤ cost y*2^2 := by have : 0 < cost y := Nat.pow_pos (by decide); omega
  have hr := drop_root hb e hy
  have h3 : unit b*base b^15*(cost y+2) ≤ 2^(z+8*((256*z).sqrt+1)-1) := by
    apply (Nat.mul_le_mul_left _ h2).trans
    unfold unit base cost
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    clear * - hr hy
    apply Nat.le_sub_of_add_le
    linear_combination (norm := (apply le_of_eq; ring)) hr + hy
  have h4 : 2^z ≤ 2^(z+8*((256*z).sqrt+1)-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : cost z = 2^(z+8*((256*z).sqrt+1)-1) * 2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rfl
  unfold step
  omega

theorem lengths (hb : 31 ≤ b) (e : b = size z) (hy : y+b*b=z)
    (hn : 2^(2*y) < n) (hn' : n ≤ 2^(2*z)) :
    copies b ≤ n ∧ ∃ i t, n = reserve b + (axes b+aux b)*(i+i)+t ∧
      t < 2*(axes b+aux b) ∧ i+i ≤ 2^(2*y) := by
  have hge := step_room hb e
  have hp : 0 < b := by omega
  have h1 : unit b^8 ≤ n := by
    rw [unit,← pow_mul]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn.le
  have h2 := (reserve_small hp).le.trans h1
  refine ⟨((copies_small hp).more (m:=8) (by decide)).le.trans h1,?_⟩
  let f := 2*(axes b+aux b)
  let i := (n-reserve b)/f
  let t := (n-reserve b)%f
  have hf : 0 < f := by unfold f axes; omega
  have h3 : n = reserve b + (axes b+aux b)*(i+i)+t := by
    have he : (axes b+aux b)*(i+i) = f*i := by unfold f; ring
    rw [he,add_assoc]
    exact (Nat.add_sub_of_le h2).symm.trans (congrArg (reserve b + ·)
      (Nat.div_add_mod _ f).symm)
  refine ⟨i,t,h3,Nat.mod_lt _ hf,?_⟩
  have h4 : unit b^2*(i+i) ≤ n :=
    (Nat.mul_le_mul_right _ (show unit b^2 ≤ axes b+aux b by unfold axes; omega)).trans
      (by omega)
  have h5 : 2^(2*z) = unit b^2 * 2^(2*y) := by
    rw [unit,← pow_mul,← pow_add]
    congr 1; omega
  rw [h5] at hn'
  exact Nat.le_of_mul_le_mul_left (h4.trans hn') (Nat.pow_pos (by have := u2 hp; omega))

variable {F : Type} [Field F] [Fintype F]

theorem closed (hn : n ≤ 2^(2*z)) (hf : Large F n) :
    Rate (walsh F (Fin n)) (cost z) := by
  induction z using Nat.strong_induction_on generalizing n with
  | ind z ih =>
    by_cases h : size z < 31
    · apply (naive F (Fin n)).more
      rw [Fintype.card_fin]
      exact tiny h hn
    let b := size z
    have hb : 31 ≤ b := Nat.le_of_not_gt h
    let y := z-b*b
    have hge := step_room hb rfl
    have hy : y+b*b=z := by unfold y; omega
    have hpos : 0 < b*b := Nat.mul_pos (by omega) (by omega)
    have hlt : y < z := by omega
    by_cases hn' : n ≤ 2^(2*y)
    · exact (ih y hlt hn' hf).more (cost_mono hlt.le)
    obtain ⟨hc,i,t,he,ht,hi⟩ := lengths hb rfl hy (lt_of_not_ge hn') hn
    have hn'' : 2^(2*y) ≤ n := by omega
    have hi' : i ≤ 2^(2*y) := by omega
    have ho : b%2=1 := by unfold b size; omega
    exact (assemble ho hb (hf.mono hc) (ih y hlt hi' (hf.mono (hi'.trans hn'')))
      (ih y hlt hi (hf.mono (hi.trans hn''))) he).more (pay hb rfl hy ht)

end Fast.Scale
