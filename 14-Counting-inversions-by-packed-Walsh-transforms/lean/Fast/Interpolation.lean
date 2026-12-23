module

public import Fast.Sample

@[expose] public section
namespace Fast
open Mat

variable {F R : Type} [Field F] {n t : ℕ}

/-- Nested evaluations with one new use of the argument at each step. -/
inductive Horner : (F → F) → ℕ → Prop where
  | nil : Horner (fun _ => 0) 0
  | step {f : F → F} {n : ℕ} (a b : F) (h : Horner f n) :
      Horner (fun x => (x-a)*f x+b) (n+1)

theorem interpolate (s : Finset R) (x : R → F)
    (hx : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j) (y : R → F) :
    ∃ f, Horner f s.card ∧ ∀ i ∈ s, f (x i) = y i := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => exact ⟨_,.nil,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf,e⟩ := ih
      (fun i hi j hj => hx i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i => (y i-y a)/(x i-x a))
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨_,.step (x a) (y a) hf,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · simp
    have ne : x i - x a ≠ 0 := by
      apply sub_ne_zero.mpr
      exact fun he => ha ((hx i hi a (Finset.mem_insert_self _ _) he) ▸ h)
    rw [e i h,mul_div_cancel₀ _ ne,sub_add_cancel]

def dotPow (a : Fin t → F) (x : F) := ∑ i, a i * x^i.val

theorem coeff {f : F → F} (h : Horner f n) (ht : n ≤ t) :
    ∃ a : Fin t → F, ∀ x, dotPow a x = f x := by
  induction h generalizing t with
  | nil => exact ⟨fun _ => 0,fun _ => by simp [dotPow]⟩
  | @step f n a b h ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨u,hu⟩ := ih (t:=t) (by omega)
      let v : Fin (t+1) → F := Fin.cons b u
      let w : Fin (t+1) → F := Fin.lastCases 0 u
      refine ⟨fun i => v i - a*w i,fun x => ?_⟩
      have hv : dotPow v x = b + f x * x := by
        rw [← hu,dotPow,dotPow,Fin.sum_univ_succ]
        simp only [v,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,
          Fin.val_succ,pow_succ,← mul_assoc,Finset.sum_mul]
      have hw : dotPow w x = f x := by
        rw [← hu,dotPow,dotPow,Fin.sum_univ_castSucc]
        simp [w]
      simp only [dotPow,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
      change dotPow v x - a*dotPow w x = _
      rw [hv,hw]
      ring

def window (m g : ℕ) := (Finset.range (m+1)).filter (Near m g)

theorem window_size (m g : ℕ) : (window m g).card ≤ 2*g+1 := by
  rw [← Finset.card_range (2*g+1)]
  apply Finset.card_le_card_of_injOn (fun a => 2*a+g-m)
  · intro a ha
    have e := (Finset.mem_filter.mp ha).2
    simp only [Finset.mem_coe,Finset.mem_range]
    unfold Near at e
    omega
  · intro a ha b hb e
    have h := (Finset.mem_filter.mp ha).2
    have k := (Finset.mem_filter.mp hb).2
    unfold Near at h k
    dsimp only at e
    omega

/-- At distances inside the window the predicted sign is exact. -/
theorem on_window {m : ℕ} (h2 : (2:F) ≠ 0) (hf : Large F m) (g : ℕ) :
    ∃ f : F → F, Horner f (window m g).card ∧
      ∀ a ≤ m, Near m g a → f (↑m-2*↑a) = chi F (a:Bit) := by
  let x (a : ℕ) := (m:F)-2*↑a
  have hx : ∀ i ∈ window m g, ∀ j ∈ window m g, x i = x j → i = j := by
    intro i hi j hj e
    have he := mul_left_cancel₀ h2 (sub_right_inj.mp e)
    apply hf i j _ _ he <;> simp only [window,Finset.mem_filter,Finset.mem_range] at hi hj <;> omega
  obtain ⟨f,hf',e⟩ := interpolate _ x hx (fun a => chi F (a:Bit))
  exact ⟨f,hf',fun i hi h => e i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)⟩

def moments (F : Type) [Field F] (t r : ℕ) : Mat F (Fin r) (Fin t) :=
  fun i a => (a.val:F)^i.val

theorem code_left {r : ℕ} (hf : Large F r) (s : Finset (Fin r)) (hs : s.card ≤ t) :
    ∃ d : Mat F (Fin t) (Fin r), ∀ a, ∀ b ∈ s,
      (d ⊚ moments F t r) a b = if a=b then 1 else 0 := by
  have h (a : Fin r) : ∃ u : Fin t → F, ∀ b ∈ s,
      dotPow u (b.val:F) = if a=b then 1 else 0 := by
    obtain ⟨f,hn,he⟩ := interpolate s (fun b => (b.val:F))
      (fun i _ j _ e => Fin.ext (hf _ _ i.isLt.le j.isLt.le e)) (fun b => if a=b then 1 else 0)
    obtain ⟨u,hu⟩ := coeff hn hs
    exact ⟨u,fun b hb => (hu _).trans (he _ hb)⟩
  choose u hu using h
  exact ⟨u,hu⟩

end Fast
