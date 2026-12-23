module

public import Fast.Repair

@[expose] public section
namespace Fast.Fixup
open Mat

variable {F R T X : Type} [Field F] [Fintype R] [Fintype T] [Fintype X]
    (E U : Mat F X X) (P : Map F (R × X) (R × X)) (H : Mat F R T)
    (D : X → Mat F T R) (a : R × X → F) (z : X → F)

def err (x : R × X → F) (y : T × X) :=
  1 * rows E (expand H (P x)) y + (-z y.2) * rows E (expand H x) y

def code (x : R × X → F) :=
  cols (fun i => liftMatrix (D i) (fun b => a (b,i)) (z i)) (err E P H z x)

def emit (b : X → F) (x : R × X → F) :=
  expand (tr H) (rows U (fun t => b t.2 * code E P H D a z x t))

def third (x : R × X → F) (t : R × X) :=
  (3/2)*P x t + (-1/2)*P (P (P x)) t

def diff (x : R × X → F) (t : R × X) :=
  1*emit E U P H D a z z x t + (-1)*P (emit E U P H D a z (fun _ => 1) x) t

def corrected (x : R × X → F) (t : R × X) :=
  1 * third P x t + 1 * diff E U P H D a z x t

def Diagonal := ∀ x t, rows E (P x) t = a t * rows E x t

omit [Fintype T] in
theorem err_act (hp : Diagonal E P a) (x : R × X → F) (i : X) :
    (fun k => err E P H z x (k,i)) =
      act H (fun b => (a (b,i)-z i) * rows E x (b,i)) := by
  funext k
  unfold err
  rw [rows_expand,rows_expand]
  simp only [expand,cols,act,one_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro b
  rw [hp]
  ring

variable [DecidableEq R] [DecidableEq X] [Fintype F] {s : X → Finset R}

omit [DecidableEq X] [Fintype F] in
theorem spectral_code (hp : Diagonal E P a) (hd : ∀ i, Decodes H (D i) (s i))
    (ha : ∀ b i, b ∉ s i → a (b,i) = z i)
    (x : R × X → F) (b : R) (i : X) (h : b ∈ s i) :
    expand (tr H) (code E P H D a z x) (b,i) =
      alpha (a (b,i)) (z i) * ((a (b,i)-z i)*rows E x (b,i)) := by
  have eq := lift_correct (hd i) (fun b => a (b,i)) (z i) (fun b => rows E x (b,i))
    (fun j => ha j i) b h
  rw [← err_act E P H a z hp x i] at eq
  exact eq

omit [DecidableEq R] in
theorem spectral_emit (hu : U ⊚ E = idm F X) (b : X → F) (x : R × X → F) (t : R × X) :
    rows E (emit E U P H D a z b x) t =
    b t.2 * expand (tr H) (code E P H D a z x) t := by
  rw [emit,rows_expand,rows_inv hu]
  simp only [expand,cols,act,Finset.mul_sum]
  apply Fintype.sum_congr
  intro k; ring

omit [Fintype R] [DecidableEq R] [DecidableEq X] [Fintype F] in
theorem spectral_third (hp : Diagonal E P a) (x : R × X → F) (t : R × X) :
    rows E (third P x) t = cubic (a t) * rows E x t := by
  unfold third
  rw [rows_mix E (fun _ => 3/2) (fun _ => -1/2) (P x) (P (P (P x))),
    hp,hp,hp,hp,cubic]
  simp only [div_eq_mul_inv]
  ring

omit [DecidableEq R] in
theorem spectral_diff (hu : U ⊚ E = idm F X) (hp : Diagonal E P a)
    (x : R × X → F) (t : R × X) :
    rows E (diff E U P H D a z x) t =
      (z t.2 - a t) * expand (tr H) (code E P H D a z x) t := by
  unfold diff
  rw [rows_mix E (fun _ => 1) (fun _ => -1) (emit E U P H D a z z x)
    (P (emit E U P H D a z (fun _ => 1) x)),hp,spectral_emit _ _ _ _ _ _ _ hu,
    spectral_emit _ _ _ _ _ _ _ hu]
  ring

theorem spectral (h2 : (2:F) ≠ 0) (hu : U ⊚ E = idm F X)
    (hp : Diagonal E P a) (hd : ∀ i, Decodes H (D i) (s i))
    (ha : ∀ b i, b ∉ s i → a (b,i) = z i)
    (hz : ∀ i, z i * z i = 1) (x : R × X → F) (t : R × X) :
    rows E (corrected E U P H D a z x) t = z t.2 * rows E x t := by
  unfold corrected
  rw [rows_mix E (fun _ => 1) (fun _ => 1) (third P x) (diff E U P H D a z x),
    one_mul,one_mul,spectral_third E P a hp,spectral_diff E U P H D a z hu hp]
  apply repair_scalar h2 _ _ _ _ (hz _)
  by_cases h : t.1 ∈ s t.2
  · exact .inr (spectral_code E P H D a z hp hd ha x t.1 t.2 h)
  exact .inl (ha t.1 t.2 h)

end Fast.Fixup
