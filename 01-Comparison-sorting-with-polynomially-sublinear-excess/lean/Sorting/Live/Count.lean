module

public import Sorting.Live.Board

@[expose] public section

/-!
# Local crowding and a bound for longer windows
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

theorem small_pieces {l : ℕ} {B : ℝ}
    (hs : v ⊆ u) (hv : ∀ x ∈ v, (f x).level = some j ∧
      a ≤ (f x).look ∧ (f x).look < a + l*q.W j)
    (h : ∀ w ⊆ u, Block w f j → (w.card:ℝ) ≤ B) :
    (v.card:ℝ) ≤ l*B := by
  let ix := fun x => ⌊((f x).look-a)/q.W j⌋₊
  have hm : Set.MapsTo ix (v : Set (Fin n)) (range l) := by
    intro x hx
    have hy := hv x hx
    exact mem_range.mpr (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hy.2.1) (q.wp j).le) |>.mpr
      ((div_lt_iff₀ (q.wp j)).mpr (by linarith only [hy.2.2])))
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply le_trans (b := ∑ _i ∈ range l, B)
  · apply sum_le_sum
    intro i _
    refine h _ ((filter_subset _ _).trans hs) ⟨a+i*q.W j,?_⟩
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    have hy := hv x hx
    have hu := (div_lt_iff₀ (q.wp j)).mp (Nat.lt_floor_add_one (((f x).look-a)/q.W j))
    have hl := (le_div_iff₀ (q.wp j)).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.2.1) (q.wp j).le))
    rw [←hi]
    unfold ix
    exact ⟨hy.1,by linarith only [hl],by linarith only [hu]⟩
  · simp

theorem slender (h : Stable u f j) (hp : ∃ ρ, P ρ) (hc : Sound P r u f)
    (hr : (r.card:ℝ) ≤ q.N + q.m) :
    ((u.filter (fun x => (f x).level = some j)).card:ℝ) ≤
      ((3*q.G*q.t:ℕ):ℝ)*q.H := by
  obtain ⟨ρ,hρ⟩ := hp
  apply small_pieces (a := 0) (filter_subset _ _)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨e,_,he'⟩ := Slot.unpack he
    have hy := hc x hx
    rw [he',Cert] at hy
    have hr' := Nat.cast_le (α := ℝ) |>.mpr (gap_le_card r x ρ)
    refine ⟨he,hy.1,?_⟩
    rw [Nat.cast_mul,mul_assoc,q.tw,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [(hy.2.2.2 ρ hρ).1,hr',hr,q.batch,q.spans j,q.np']
  · exact fun w hw hh => Nat.cast_le.mpr (h w hw hh).le

/-- Count active labels whose window could be enlarged by a single insertion. -/
def Hit (b : ℝ) (s : q.Slot) (j : q.Level) :=
  s.level = some j ∧ s.look ≤ b ∧ b ≤ s.look + 2*q.D j

open scoped Classical in
theorem congestion (h : Packed u f) (b : ℝ) (j : q.Level) :
    ((u.filter (fun x => Hit b (f x) j)).card:ℝ) ≤ ((3*q.t:ℕ):ℝ)*(q.σ*q.D j) := by
  apply small_pieces (a := b-2*q.D j) (filter_subset _ _) _ (h j)
  intro x hx
  obtain ⟨he,hx₁,hx₂⟩ := (mem_filter.mp hx).2
  rw [Nat.cast_mul,mul_assoc,q.tw,Nat.cast_ofNat]
  exact ⟨he,by linarith only [hx₂],by linarith only [hx₁,q.dp j]⟩


open scoped Classical
def toll (b : ℝ) (s : q.Slot) :=
  ∑ j : q.Level, if Hit b s j then q.rate j else 0

def reserve (q : Board) := (q.J:ℝ)*(3*q.t*q.σ*q.t*q.t)

theorem reserve_nn (q : Board) : 0 ≤ q.reserve := by
  have := q.sp
  unfold reserve
  positivity

theorem toll_pays {s : q.Slot} (h : Hit a s j) : q.rate j ≤ toll a s := by
  unfold toll
  apply le_trans _ (single_le_sum (f := fun i => if Hit a s i then q.rate i else 0)
    (s := univ) (fun i _ => ite_nonneg (q.rp i).le le_rfl) (mem_univ j))
  rw [ite_eq_left h]

theorem toll_nn {s : q.Slot} : 0 ≤ toll a s :=
  sum_nonneg (fun i _ => ite_nonneg (q.rp i).le le_rfl)

theorem reserve_covers (h : Packed u f) (b : ℝ) :
    ∑ x ∈ u, toll b (f x) ≤ q.reserve := by
  unfold toll
  rw [sum_comm]
  apply le_trans (b := ∑ _j : q.Level, 3*(q.t:ℝ)*q.σ*q.t*q.t)
  · apply sum_le_sum
    intro i _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (congestion h b i) (q.rp i).le)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have he := q.rw' i
    calc
      _ = 3*q.t*q.σ*q.t*(q.rate i*q.W i) := by rw [←q.tw i];ring
      _ ≤ _ := by rw [he]
  · simp [reserve]

theorem stable_or_group (u : Finset (Fin n)) (f : q.Map n) :
    (∀ j, Stable u f j) ∨
    ∃ (j : q.Level) (g : Finset (Fin n)), g ⊆ u ∧ g.card = q.H ∧
        Block g f j ∧ ∀ i < j, Stable u f i := by
  by_cases hh : ∀ j, Stable u f j
  · exact .inl hh
  right
  let bad := univ.filter (fun i => ¬Stable u f i)
  have hp : bad.Nonempty := by
    obtain ⟨j,hj⟩ := not_forall.mp hh
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let j := bad.min' hp
  have hv : ¬Stable u f j := (mem_filter.mp (bad.min'_mem hp)).2
  unfold Stable at hv
  push Not at hv
  obtain ⟨v,hv,⟨d,hd⟩,hc⟩ := hv
  obtain ⟨g,hg,hc'⟩ := exists_subset_card_eq hc
  refine ⟨j,g,hg.trans hv,hc',⟨d,fun x hx => hd x (hg hx)⟩,?_⟩
  intro i hi
  by_contra hs
  exact hi.not_ge (bad.min'_le i (mem_filter.mpr ⟨mem_univ i,hs⟩))


end
end Sorting.Live.Board
