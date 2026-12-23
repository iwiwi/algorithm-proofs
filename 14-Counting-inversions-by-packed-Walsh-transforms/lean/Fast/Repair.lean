module

public import Fast.Prediction

@[expose] public section
namespace Fast
open Mat

variable {F R T X A B : Type} [Field F] [Fintype R] [Fintype T] [Fintype X]
    [Fintype A] [Fintype B] {c : ℕ}

def rows (M : Mat F X X) (x : R × X → F) (t : R × X) :=
  act M (fun i => x (t.1,i)) t.2

def cols (M : X → Mat F A B) (x : A × X → F) (t : B × X) :=
  act (M t.2) (fun i => x (i,t.2)) t.1

def expand (M : Mat F A B) (x : A × X → F) := cols (fun _ => M) x

def tr (M : Mat F A B) : Mat F B A := fun i j => M j i

theorem cost_rows {M : Mat F X X} (h : Rate M c) :
    Cost (rows (R:=R) M) (Fintype.card R*(Fintype.card X*c)) :=
  Cost.batch h

theorem cost_cols (M : X → Mat F A B) :
    Cost (cols M) (Fintype.card B*Fintype.card X*(Fintype.card A+1)) := by
  rw [← Fintype.card_prod]
  exact Cost.reduce (J:=B × X) (fun t => M t.2 t.1) (fun t i => (i,t.2))

theorem cost_expand (M : Mat F A B) :
    Cost (expand (X:=X) M) (Fintype.card B*Fintype.card X*(Fintype.card A+1)) :=
  cost_cols _

omit [Fintype B] in
theorem rows_expand (M : Mat F X X) (H : Mat F A B) (x : A × X → F) :
    rows M (expand H x) = expand H (rows M x) := by
  funext t
  exact act_sum M (H t.1) (fun a i => x (a,i)) t.2

omit [Fintype R] in
theorem rows_mul (M N : Mat F X X) (x : R × X → F) :
    rows M (rows N x) = rows (M ⊚ N) x := by
  funext t
  exact congrFun (act_mul M N (fun i => x (t.1,i))).symm t.2

omit [Fintype R] in
theorem rows_id [DecidableEq X] (x : R × X → F) : rows (idm F X) x = x := by
  funext t
  simp [rows]

omit [Fintype R] in
theorem rows_inj [DecidableEq X] {E U : Mat F X X} (h : U ⊚ E = idm F X) :
    Function.Injective (rows (R:=R) E) := by
  intro x y e
  have u := congrArg (rows U) e
  simpa only [rows_mul,h,rows_id] using u

theorem rows_inv [DecidableEq X] [Fintype F] {E U : Mat F X X} (h : U ⊚ E = idm F X)
    (x : R × X → F) : rows E (rows U x) = x := by
  classical
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (rows_inj (R:=R) h) x
  rw [rows_mul U E,h,rows_id]

omit [Fintype R] in
theorem rows_mix (E : Mat F X X) (a b : R → F) (x y : R × X → F) (t : R × X) :
    rows E (fun u => a u.1 * x u + b u.1 * y u) t =
      a t.1 * rows E x t + b t.1 * rows E y t :=
  act_mix E (fun i => x (t.1,i)) (fun i => y (t.1,i)) (a t.1) (b t.1) t.2

/-- Decoder on an exceptional set. -/
def Decodes [DecidableEq R] (H : Mat F R T) (D : Mat F T R) (s : Finset R) :=
  ∀ a, ∀ b ∈ s, (D ⊚ H) a b = if a=b then 1 else 0

variable [DecidableEq R] {H : Mat F R T} {D : Mat F T R} {s : Finset R}

theorem decode (h : Decodes H D s) (e : R → F) (he : ∀ b, b ∉ s → e b = 0) :
    act D (act H e) = e := by
  rw [← act_mul]
  funext a
  have hh : ∀ b, (D ⊚ H) a b * e b = (if a=b then 1 else 0) * e b := by
    intro b
    by_cases hb : b ∈ s
    · rw [h a b hb]
    simp [he b hb]
  simp [act,hh,ite_mul]

theorem encode (h : Decodes H D s) (y : R → F) (a : R) (ha : a ∈ s) :
    act (tr H) (act (tr D) y) a = y a := by
  rw [← act_mul]
  have e : ∀ b, (tr H ⊚ tr D) a b = if b=a then 1 else 0 := by
    intro b
    rw [← h b a ha]
    exact Fintype.sum_congr _ _ fun k => mul_comm _ _
  simp [act,e,ite_mul]

def alpha (a z : F) := -(a+2*z)/2
def cubic (a : F) := (3*a-a*a*a)/2

theorem repair_scalar (h2 : (2:F) ≠ 0) (a z x y : F) (hz : z*z=1)
    (h : a = z ∨ y = alpha a z * ((a-z)*x)) :
    cubic a * x + (z-a)*y = z*x := by
  apply mul_left_cancel₀ h2
  unfold cubic alpha at *
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ h2]
  rcases h with rfl|rfl
  · rw [sub_self,zero_mul,mul_zero,add_zero,hz]
    ring
  · rw [mul_left_comm 2 (z-a),← mul_assoc 2,mul_div_cancel₀ _ h2]
    linear_combination (-3*a*x+2*z*x)*hz

/-- Recover the exceptional spectral error vector, rescale it, then
interpolate by the transpose of the decoder. -/
def liftMatrix (D : Mat F T R) (a : R → F) (z : F) : Mat F T T :=
  tr D ⊚ (fun i j => alpha (a i) z * D i j)

omit [DecidableEq R] in
theorem lift_apply (a : R → F) (z : F) (u : T → F) :
    act (liftMatrix D a z) u = act (tr D) (fun i => alpha (a i) z * act D u i) := by
  rw [liftMatrix,act_mul]
  congr 1
  funext i
  simp only [act,Finset.mul_sum,mul_assoc]

theorem lift_correct (h : Decodes H D s) (a : R → F) (z : F) (u : R → F)
    (ha : ∀ i, i ∉ s → a i = z) (i : R) (hi : i ∈ s) :
    act (tr H) (act (liftMatrix D a z) (act H (fun j => (a j-z)*u j))) i =
      alpha (a i) z * ((a i-z)*u i) := by
  rw [lift_apply,encode h _ i hi]
  rw [decode h _ (fun b hb => by simp [ha b hb])]

end Fast
