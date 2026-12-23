module

public import Fast.Axis

@[expose] public section
namespace Fast
open Mat

/-- The main coordinates are indexed by J, the shared auxiliary coordinates by D. -/
abbrev Shape (J D A : Type) := (J → A) × (D → A)
abbrev Local (D A : Type) := Option D → A

variable {F J D A : Type} [Field F]

def focus (j : J) (p : Shape J D A) : Local D A :=
  (splitOpt D A).symm (p.1 j,p.2)

@[simp] theorem focus_none (j : J) (p : Shape J D A) : focus j p none = p.1 j := rfl
@[simp] theorem focus_some (j : J) (p : Shape J D A) (d : D) :
    focus j p (some d) = p.2 d := rfl

abbrev Rest (j : J) (A : Type) := {i : J // i ≠ j} → A

def rest (j : J) (p : Shape J D A) : Rest j A := fun i => p.1 i

def zoom [DecidableEq J] (j : J) : Shape J D A ≃ Rest j A × Local D A :=
  let e := (Equiv.piSplitAt j (fun _ => A)).trans (Equiv.prodComm _ _)
  ((Equiv.prodCongr e (Equiv.refl (D → A))).trans (Equiv.prodAssoc _ _ _)).trans
    (Equiv.prodCongr (Equiv.refl _) (splitOpt D A).symm)

theorem zoom_apply [DecidableEq J] (j : J) (p : Shape J D A) :
    zoom j p = (rest j p,focus j p) := rfl

theorem rest_eq {j : J} {x y : Shape J D A} :
    rest j x = rest j y ↔ ∀ i, i ≠ j → x.1 i = y.1 i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.2⟩

theorem coords_eq {j : J} {x y : Shape J D A} :
    (rest j x = rest j y ∧ x.1 j = y.1 j) ↔ x.1 = y.1 := by
  rw [rest_eq]
  constructor
  · intro h; funext i
    by_cases e : i = j
    · rw [e,h.2]
    exact h.1 i e
  · intro h; simp [h]

variable [Fintype J] [DecidableEq J] [DecidableEq A]

def along (j : J) (M : Mat F (Local D A) (Local D A)) :
    Mat F (Shape J D A) (Shape J D A) :=
  Mat.re (Mat.idm F (Rest j A) ⊠ M) (zoom j) (zoom j)

theorem along_apply (j : J) (M : Mat F (Local D A) (Local D A)) (x y : Shape J D A) :
    along j M x y = if rest j x = rest j y then M (focus j x) (focus j y) else 0 := by
  simp only [along,re,kron,idm,zoom_apply,ite_mul,one_mul,zero_mul,eq_comm (a:=rest j y)]

variable [Fintype A] [Fintype D] [DecidableEq D]

theorem along_mul (j : J) (M N : Mat F (Local D A) (Local D A)) :
    along j (M ⊚ N) = along j M ⊚ along j N := by
  rw [along,along,along,mul_re,mul_kron,id_mul]

theorem rate_along {c : ℕ} {M : Mat F (Local D A) (Local D A)} (j : J) (h : Rate M c) :
    Rate (along j M) c := by
  rw [← Nat.zero_add c]
  exact ((Rate.idm _ _).kron h).re _

def applyLocal (j : J) (e : Equiv.Perm (Local D A)) : Equiv.Perm (Shape J D A) :=
  ((zoom j).trans (Equiv.prodCongr (Equiv.refl _) e)).trans (zoom j).symm

omit [Fintype A] [Fintype D] [DecidableEq D] in
theorem along_re (j : J) (M : Mat F (Local D A) (Local D A)) (a b : Equiv.Perm (Local D A)) :
    along j (re M a b) = re (along j M) (applyLocal j a) (applyLocal j b) := by
  funext x y
  simp [along,re,applyLocal,kron]

omit [Fintype A] [DecidableEq D] in
theorem along_id (j : J) :
    along j (Mat.idm F (Local D A)) = Mat.idm F (Shape J D A) := by
  rw [along,kron_id]
  funext x y
  simp [re,idm]

omit [Fintype A] [DecidableEq D] in
theorem along_perm (j : J) (a b : Equiv.Perm (Local D A)) :
    along j (re (Mat.idm F (Local D A)) a b) =
      re (Mat.idm F (Shape J D A)) (applyLocal j a) (applyLocal j b) := by
  rw [along_re,along_id]

def oneAxis (j : J) (M : Mat F A A) : Mat F (J → A) (J → A) :=
  tensor (fun k => if j = k then M else Mat.idm F A)

omit [Fintype A] [Fintype D] [DecidableEq D] in
theorem oneAxis_apply (j : J) (M : Mat F A A) (x y : Shape J D A) :
    oneAxis j M x.1 y.1 =
      if rest j x = rest j y then M (x.1 j) (y.1 j) else 0 := by
  unfold oneAxis tensor
  by_cases h : rest j x = rest j y
  · rw [ite_eq_left h,Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi,idm,rest_eq.mp h i hi]
    · simp
  rw [ite_eq_right h]
  rw [rest_eq] at h
  push Not at h
  obtain ⟨i,hi,hx⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Ne.symm hi, idm, Ne.symm hx]

omit [Fintype A] [DecidableEq D] in
theorem along_tensor (j : J) (M : Mat F A A) :
    along j (power (Option D) M) = oneAxis j M ⊠ power D M := by
  funext x y
  rw [along_apply,kron,oneAxis_apply,ite_mul,zero_mul]
  simp only [power,tensor,Fintype.prod_option,focus_none,focus_some]

end Fast
