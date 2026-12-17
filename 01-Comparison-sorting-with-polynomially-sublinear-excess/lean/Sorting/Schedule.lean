module

public import Sorting.Batch

@[expose] public section

/-!
# From one batch to a whole sorting tree

We use the same batch size and error rate throughout. This also proves
the bound for insertion into a chain of arbitrary initial length.
-/

namespace Sorting
open Finset
noncomputable section

/-- Insert m items whenever the current chain contains at least h items. -/
def BatchBound (m h : ℕ) (e : ℝ) : Prop :=
  ∀ {n : ℕ} {r u : Finset (Fin n)} {P : Promise n} {b : ℝ},
    h ≤ r.card → u.card = m → Disjoint r u → Known P r →
    (∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) →
    CanSort P (b + (m:ℝ)*lg (r.card + 1:ℝ) + m*e)

variable {m h n : ℕ} {e : ℝ} {r : Finset (Fin n)} {P : Promise n}

def budget (n j m h : ℕ) (e : ℝ) : ℝ :=
  ent n - ent j + (n-j:ℝ)*e + ((h-j:ℕ):ℝ) + m

theorem BatchBound.schedule (hb : BatchBound m h e) (hm : 0 < m) (he : 0 ≤ e)
    (hr : Known P r) : CanSort P (budget n r.card m h e) := by
  induction hd : n - r.card using Nat.strong_induction_on generalizing P r with
  | ind d ih =>
    have hn := card_le_n r
    rcases lt_or_ge (n-r.card) m with hlast|hnext
    · have hsmall : (n:ℝ) - r.card < m := by
        rw [← Nat.cast_sub hn]
        exact_mod_cast hlast
      apply (binary hr).mono (fun _ h => h)
      have hn' : (r.card:ℝ) ≤ n := by exact_mod_cast hn
      unfold budget
      linarith [mul_nonneg (sub_nonneg.mpr hn') he,Nat.cast_nonneg (α := ℝ) (h-r.card)]
    rcases lt_or_ge r.card h with hsmall|hbig
    · obtain ⟨x,hx⟩ := outside (show r.card < n by omega)
      have hc := card_insert_of_notMem hx
      have ht : n - (insert x r).card < d := by omega
      apply CanSort.mono (insert_one (b := budget n (insert x r).card m h e) hx hr
        (fun _ _ hQ => ih _ ht hQ rfl)) (fun _ h => h)
      have h₁ : h - r.card = h - (r.card+1) + 1 := by omega
      unfold budget
      rw [hc,h₁,ent_succ,Nat.cast_succ,Nat.cast_succ]
      linarith
    · obtain ⟨u,hu,hu'⟩ := exists_subset_card_eq
        (show m ≤ rᶜ.card by simpa only [card_compl,Fintype.card_fin] using hnext)
      have hru := disjoint_of_subset_right hu disjoint_compl_right
      have hc : (r ∪ u).card = r.card + m := by rw [card_union_of_disjoint hru,hu']
      have ht : n - (r ∪ u).card < d := by omega
      apply CanSort.mono (hb (b := budget n (r ∪ u).card m h e) hbig hu' hru hr
        (fun _ _ hQ => ih _ ht hQ rfl)) (fun _ h => h)
      unfold budget
      rw [hc,Nat.sub_eq_zero_of_le hbig,Nat.sub_eq_zero_of_le
        (show h ≤ r.card + m by omega), Nat.cast_add]
      linarith [ent_batch r.card m]

/-- Integer sizes for constructing a scale at any reference length above
the threshold. -/
structure Plan (c : Params) where
  a : ℕ
  t : ℕ
  X : ℕ
  a_big : 2*c.p ≤ a
  a_six : 6 ≤ a
  t_big : 2 ≤ t
  X_eq : X = t^a
  X_big : 8*t^3 ≤ X
  rate : 1/(t:ℝ) ≤ c.rate
  gain : 1/(t:ℝ) ≤ c.gain
  min : c.minLength ≤ t

namespace Plan
variable {c : Params} (q : Plan c)

def batchSize : ℕ := q.X^8
def threshold : ℕ := q.X^3*(q.batchSize+1)
def θ : ℝ := (q.a:ℝ)⁻¹

theorem tp : 0 < q.t := by have := q.t_big; omega
theorem eight : 8*q.t ≤ q.X := (Nat.mul_le_mul_left _ (Nat.le_self_pow
    (show (3:ℕ) ≠ 0 by decide) _)).trans q.X_big
theorem tx : q.t ≤ q.X := by have := q.eight; omega
theorem xp : 0 < q.X := q.tp.trans_le q.tx
theorem xm : q.X ≤ q.batchSize := Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _
theorem mp : 0 < q.batchSize := q.xp.trans_le q.xm

theorem overhead : (q.threshold + q.batchSize)*q.t ≤ q.X^12 := by
  have hm : 1 ≤ q.batchSize := q.mp
  have h3 : 1 ≤ q.X^3 := Nat.pow_pos q.xp
  have ht : q.threshold + q.batchSize ≤ 3*q.X^11 := by
    calc
      _ ≤ q.X^3*(q.batchSize+q.batchSize) + q.X^3*q.batchSize := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _))
          (Nat.le_mul_of_pos_left _ h3)
      _ = 3*q.X^11 := by unfold batchSize;ring
  calc
    _ ≤ 3*q.X^11*q.t := Nat.mul_le_mul_right _ ht
    _ = q.X^11*(3*q.t) := by ring
    _ ≤ q.X^11*q.X := Nat.mul_le_mul_left _ (by have := q.eight;omega)
    _ = _ := by ring

theorem cell_cost : ((q.X^3+1)*(q.X^3+1)*(q.X*2))*q.t ≤ q.batchSize := by
  have h3 : q.X^3+1 ≤ 2*q.X^3 := by have : 0 < q.X^3 := Nat.pow_pos q.xp;omega
  calc
    _ ≤ (2*q.X^3)*(2*q.X^3)*(q.X*2)*q.t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h3 h3))
    _ = q.X^7*(8*q.t) := by ring
    _ ≤ q.X^7*q.X := Nat.mul_le_mul_left _ q.eight
    _ = _ := by unfold batchSize;ring

def scale (N : ℝ) (h : (q.threshold:ℝ) ≤ N) : Scale c :=
  have ht : 0 < (q.X:ℝ) := by exact_mod_cast q.xp
  have hw : (q.batchSize:ℝ)+1 ≤ N / ((q.X^3:ℕ):ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos q.xp)),mul_comm]
    simpa only [threshold,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  { a := q.a
    t := q.t
    X := q.X
    m := q.batchSize
    w := N / ((q.X^3:ℕ):ℝ)
    a_pos := by have := q.a_six;omega
    a_big := q.a_big
    t_big := q.t_big
    X_eq := q.X_eq
    X_big := q.X_big
    rate := q.rate
    gain := q.gain
    w_big := hw
    w_min := q.min.trans ((le_add_of_le_of_nonneg (Nat.cast_le.mpr (q.tx.trans q.xm))
      zero_le_one).trans hw) }

theorem bound (hc : ContinuousRound c q.θ) : BatchBound q.batchSize q.threshold (2/q.t) := by
  intro n r u P b h hm hd hr cont
  have hN : (q.threshold:ℝ) ≤ (r.card:ℝ) + 1 :=
    (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one)
  let s := q.scale _ hN
  have hx : (0:ℝ) < q.X := by exact_mod_cast q.xp
  have ht : (0:ℝ) < q.t := by exact_mod_cast q.tp
  have hNs : s.N = r.card + (1:ℝ) := by
    change ((q.X^3:ℕ):ℝ) * (((r.card:ℝ)+1) / ((q.X^3:ℕ):ℝ)) = _
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.pow_pos q.xp)).ne']
  have hsp : s.spare ≤ (q.batchSize:ℝ)/q.t := by
    rw [le_div_iff₀ ht,Scale.spare]
    unfold Cell
    rw [Fintype.card_prod,Fintype.card_fin]
    change ((((q.X^3+1)*(q.X^3+1):ℕ):ℝ) * ((q.X:ℝ)*2)) * q.t ≤ (q.batchSize:ℝ)
    exact_mod_cast q.cell_cost
  apply (Scale.batch (s := s) hc hd hm hr hNs cont).mono (fun _ h => h)
  change b + (q.batchSize:ℝ) * (lg (r.card + 1:ℝ) + 1/(q.t:ℝ)) + s.spare ≤ _
  apply le_trans (add_le_add_right hsp _)
  exact le_of_eq (by ring)

end Plan
end
end Sorting
