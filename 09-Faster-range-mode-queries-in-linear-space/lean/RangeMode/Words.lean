module

public import RangeMode.Magnitude

@[expose] public section

namespace RangeMode.Thin
open Rule

def SmallMem (mem : Mem) (n F : Nat) : Prop := ∀ i < n, (mem i).natAbs ≤ F

theorem pack_small {f : Nat → Mem} {n w F : Nat} (h : ∀ i < n, SmallMem (f i) w F) :
    SmallMem (pack w f) (n*w) F := by
  intro i hi
  have hw := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  exact h _ ((Nat.div_lt_iff_lt_mul hw).mpr hi) _ (Nat.mod_lt _ hw)

theorem append_small {a b : Mem} {m n F : Nat} (ha : SmallMem a m F) (hb : SmallMem b n F) :
    SmallMem (append m a b) (m+n) F := by
  intro i hi
  rw [append]
  split
  · exact ha i (by assumption)
  · exact hb _ (by omega)

def magnitude (m t F : Nat) := 2^t * ((scale m)^t * F)^2

theorem mag_step (m t F : Nat) :
    magnitude m t (scale m*F) ≤ magnitude m (t+1) F := by
  unfold magnitude
  rw [Nat.pow_succ (scale m), Nat.mul_assoc ((scale m)^t)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem dot_mag (m t F : Nat) : 2^t * (F*F) ≤ magnitude m t F := by
  rw [magnitude,Nat.pow_two]
  have h := Nat.le_mul_of_pos_left F (Nat.pow_pos (scale_pos m) (n := t))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

theorem small_build {m r c t s F : Nat} {X Y : Matrix}
    (hx : Bounded X (rows m r t) (2^t) F) (hy : Bounded Y (cols m c t) (2^t) F) :
    SmallMem (build m r c t s X Y) (slots m r c t s) (magnitude m t F) := by
  induction t generalizing s F X Y with
  | zero =>
    cases s with
    | zero =>
      rw [build,slots]
      exact pack_small fun _ hi _ hj => Nat.le_trans (entry_bound hx hy hi hj) (dot_mag _ _ _)
    | succ s =>
      rw [build,slots]
      rw [rows_zero] at hx; rw [cols_zero] at hy
      have hv : F ≤ magnitude m 0 F := by
        simp [magnitude]; exact Nat.le_self_pow (by decide) F
      exact append_small (fun i hi => Nat.le_trans (hx i hi 0 (by decide)) hv)
        (fun i hi => Nat.le_trans (hy i hi 0 (by decide)) hv)
  | succ t ih =>
    cases s with
    | zero =>
      rw [build,slots]
      exact pack_small fun _ hi _ hj => Nat.le_trans (entry_bound hx hy hi hj) (dot_mag _ _ _)
    | succ s =>
      rw [build,slots]
      rw [rows_step, Nat.pow_succ, Nat.mul_comm (2^t)] at hx
      rw [cols_step, Nat.pow_succ, Nat.mul_comm (2^t)] at hy
      apply append_small
      · apply pack_small
        intro id hi
        obtain ⟨hu,hv⟩ := private_inputs hx hy hi
        exact fun i hh => Nat.le_trans (ih hu hv i hh) (mag_step _ _ _)
      · apply pack_small
        intro id hi
        obtain ⟨hu,hv⟩ := shared_inputs hx hy hi
        exact fun i hh => Nat.le_trans (ih hu hv i hh) (mag_step _ _ _)

theorem family_small (z : Shape) (P : Prefixes) :
    SmallMem (z.family P) z.prodWords (magnitude z.m z.t 1) := by
  apply pack_small
  intro id _
  apply small_build
  · intro i _ j _
    unfold Bucket.X; split <;> decide
  · intro i _ j _
    unfold Bucket.Y; split <;> decide

end RangeMode.Thin

namespace RangeMode.Plan
open Rule Thin

theorem scale_bound (p : Plan) : scale p.m ≤ 2^(4*p.k) := by
  have hk := p.k_pos
  rw [scale,p.m_step]
  calc
    _ ≤ 2^3 * 2^p.k := Nat.mul_le_mul (by decide) (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem magnitude_bound {p : Plan} (h : p.ThinEnough) :
    magnitude p.m p.t 1 ≤ p.N := by
  have hk := p.k_pos
  have he : (scale p.m)^p.t ≤ p.d^(20*p.k) := by
    apply Nat.le_trans (Nat.pow_le_pow_left p.scale_bound _)
    rw [d, ← Nat.pow_mul, ← Nat.pow_mul, t]
    exact Nat.le_of_eq (congrArg (fun a => 2^a) (by grind))
  rw [magnitude, Nat.mul_one, dimPower]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact fitsPower h (by omega)

theorem product_word_bound {p : Plan} (h : p.ThinEnough) (P : Prefixes) :
    SmallMem (p.shape.family P) p.shape.prodWords p.N := by
  intro i hi
  exact Nat.le_trans (family_small _ _ _ hi) (magnitude_bound h)

end RangeMode.Plan
