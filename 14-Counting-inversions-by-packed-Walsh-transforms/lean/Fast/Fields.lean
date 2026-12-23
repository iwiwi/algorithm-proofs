module

public import Fast.Logic

@[expose] public section
namespace Fast.Tab

/-- Little-endian fields of equal width. -/
def get (d z i : ℕ) := z/2^(i*d)%2^d
def join {n : ℕ} (d : ℕ) (f : Fin n → ℕ) := ∑ i, 2^(i.val*d)*f i

variable {d z i j n : ℕ}

theorem get_lt (d z i : ℕ) : get d z i < 2^d := Nat.mod_lt _ (by positivity)

@[simp] theorem get_zero (d z : ℕ) : get d z 0 = z%2^d := by simp [get]

theorem get_succ (d z i : ℕ) : get d z (i+1) = get d (z/2^d) i := by
  rw [get,get,Nat.div_div_eq_div_mul,← pow_add,add_mul,one_mul,add_comm (i*d)]

theorem join_succ (f : Fin (n+1) → ℕ) :
    join d f = f 0 + 2^d * join d (fun i => f i.succ) := by
  unfold join
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_mul,pow_zero,one_mul,Fin.val_succ,add_mul,one_mul,
    pow_add,Finset.mul_sum]
  congr 1
  apply Fintype.sum_congr
  intro j; ring

theorem join_lt {f : Fin n → ℕ} (h : ∀ i, f i < 2^d) : join d f < 2^(n*d) := by
  induction n with
  | zero => simp [join]
  | succ n ih =>
    rw [join_succ,add_mul,one_mul,add_comm (n*d),pow_add]
    have e := Nat.mul_le_mul_left (2^d) (ih (fun i => h i.succ) :
      join d (fun i : Fin n => f i.succ) + 1 ≤ 2^(n*d))
    rw [Nat.mul_succ] at e
    have := h 0
    omega

theorem get_join {f : Fin n → ℕ} (h : ∀ i, f i < 2^d) (i : Fin n) :
    get d (join d f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [join_succ]
    cases i using Fin.cases with
    | zero => simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [Fin.val_succ,get_succ,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (h 0),zero_add]
      exact ih (fun j => h j.succ) i

theorem join_get (hz : z < 2^(n*d)) :
    join d (fun i : Fin n => get d z i.val) = z := by
  induction n generalizing z with
  | zero => simp at hz; simp [join,hz]
  | succ n ih =>
    rw [join_succ]
    simp only [Fin.val_zero,get_zero,Fin.val_succ,get_succ]
    rw [add_mul,one_mul,pow_add] at hz
    rw [ih ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hz),Nat.mod_add_div]

theorem word_eq {y : ℕ} (hz : z < 2^(n*d)) (hy : y < 2^(n*d))
    (e : ∀ i : Fin n, get d z i.val = get d y i.val) : z=y := by
  have h := congrArg (join d) (funext e)
  rwa [join_get hz,join_get hy] at h

theorem field_get (d m z i : ℕ) (j : Fin m) :
    get d (get (m*d) z i) j.val = get d z (i*m+j.val) := by
  unfold get
  have e : 2^(m*d) = 2^(j.val*d)*2^((m-j.val)*d) := by
    rw [← pow_add,← Nat.add_mul,Nat.add_sub_of_le j.isLt.le]
  rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _
    (Nat.le_mul_of_pos_left _ (show 0 < m-j.val by omega))),
    Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_assoc,← Nat.add_mul]

variable {X A : Type} {Γ : Scope X A} {v w a b : X → ℕ}

def Form.read (z : Form Γ v) (d : Form Γ w) (i : Form Γ a)
    (hd : ∀ x, w x < Γ.width x) (hi : ∀ x, a x*w x < Γ.width x) :
    Form Γ (fun x => get (w x) (v x) (a x)) :=
  let h := (i.mul d (fun x => (hi x).trans Nat.lt_two_pow_self)).pow hi
  (z.div h (fun _ => by positivity)).rem (d.pow hd) (fun _ => by positivity)

def Form.joined (len : Form Γ b) (d : Form Γ w) {f : Fiber b → ℕ}
    (z : Form len.child f) (hd : ∀ x, b x*w x < Γ.width x)
    (hf : ∀ x, f x < 2^(w x.1)) : Form Γ (fun x => join (w x) (fun i => f ⟨x,i⟩)) := by
  have h (x : Fiber b) : x.2.val*w x.1 < len.child.width x :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ x.2.isLt.le) (hd x.1)
  let po := (len.idx.mul (d.lift len) (fun x => (h x).trans Nat.lt_two_pow_self)).pow h
  have e (x : X) : join (w x) (fun i => f ⟨x,i⟩) < Γ.cap x :=
    lt_trans (join_lt (fun i => hf ⟨x,i⟩)) (Nat.pow_lt_pow_right (by decide) (hd x))
  have em (x : Fiber b) : 2^(x.2.val*w x.1)*f x < len.child.cap x :=
    lt_of_le_of_lt (Finset.single_le_sum (f:=fun i : Fin (b x.1) =>
        2^(i.val*w x.1)*f ⟨x.1,i⟩) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.2)) (e x.1)
  exact len.sum (po.mul z em) e

end Fast.Tab
