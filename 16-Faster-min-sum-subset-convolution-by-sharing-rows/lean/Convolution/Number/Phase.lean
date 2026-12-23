module

public import Convolution.Number.Roots
public import Convolution.Share.Phase

@[expose] public section
set_option autoImplicit false

/-!
## Extending a phase

Raise the modulus from L to Lp. Add L times the powers of a field
element to the weights. For unequal rows at most m choices survive from
each previously surviving test. Equal rows count the same for every choice.
-/

namespace MSSC

def geom (a m : Nat) := (List.range m).map fun i => a^(i+1)
def bump (w : Weights) (L a : Nat) :=
  w.zipWith (fun b c => b + L*c) (geom a w.length)

@[simp] theorem geom_length (a m : Nat) : (geom a m).length = m := by simp [geom]
@[simp] theorem bump_length (w : Weights) (L a : Nat) : (bump w L a).length = w.length :=
  by simp [bump]

theorem geom_succ (a m : Nat) :
    geom a (m+1) = a :: (geom a m).map (a*·) := by
  rw [geom,List.range_succ_eq_map,geom]
  simp [List.map_map,Function.comp_def,Nat.pow_succ,Nat.mul_comm a]

variable {a b : Mask} {w : Weights} {L m p : Nat}

theorem phase_scale (z : Nat) (w : Weights) (a : Mask) :
    phase (w.map (z*·)) a = z * phase w a := by
  induction w generalizing a with
  | nil => simp [phase,total]
  | cons v w ih =>
    cases a with
    | nil => simp [phase,total]
    | cons x a => cases x <;> simp [ih,Int.mul_add]

theorem phase_plus (L : Nat) (w v : Weights) (a : Mask) (h : w.length = v.length) :
    phase (w.zipWith (fun x y => x + L*y) v) a = phase w a + L * phase v a := by
  induction w generalizing v a with
  | nil =>
    have hv : v = [] := by simpa using h.symm
    subst v; simp [phase,total]
  | cons u w ih =>
    cases v with
    | nil => simp at h
    | cons z v =>
      cases a with
      | nil => simp [phase,total]
      | cons x a =>
        simp at h
        cases x <;> simp [ih v a h,Int.mul_add] <;> omega

def digitDiff (x y : Bool) : Int := (if x then 1 else 0) - (if y then 1 else 0)
def coeffs (a b : Mask) := a.zipWith digitDiff b

theorem geom_eval (ha : a.length = m) (hb : b.length = m) (t : Nat) :
    phase (geom t m) a - phase (geom t m) b =
      t * Polynomial.eval (coeffs a b) t := by
  induction m generalizing a b with
  | zero => simp at ha hb; subst a b; simp [coeffs,Polynomial.eval]
  | succ m ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.length_cons,Nat.succ.injEq] at ha hb
        rw [geom_succ,phase_cons,phase_cons,phase_scale,phase_scale]
        have hi := ih ha hb
        change _ = t * Polynomial.eval (digitDiff x y :: coeffs a b) t
        rw [Polynomial.eval.eq_2]
        cases x <;> cases y <;> simp [digitDiff] <;> grind

theorem coeffs_equal (hp : Prime p) (ha : a.length = b.length)
    (h : ∀ c ∈ coeffs a b, (p:Int) ∣ c) : a = b := by
  induction a generalizing b with
  | nil => simpa using ha.symm
  | cons x a ih =>
    cases b with
    | nil => simp at ha
    | cons y b =>
      change ∀ c ∈ digitDiff x y :: coeffs a b, (p:Int) ∣ c at h
      have he := h _ (List.mem_cons_self ..)
      have eq : digitDiff x y = 0 := by
        apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
        have := hp.ge
        cases x <;> cases y <;> simp [digitDiff] <;> omega
      have xy : x = y := by cases x <;> cases y <;> simp_all [digitDiff]
      exact List.cons.injEq .. |>.mpr ⟨xy,ih (by simpa using ha)
        (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

def accepts (L : Nat) (w : Weights) (a b : Mask) (z : Int) :=
  (L:Int) ∣ z + phase w a - phase w b

instance (L : Nat) (w : Weights) (a b : Mask) (z : Int) :
    Decidable (accepts L w a b z) := by unfold accepts; infer_instance

theorem bumped (ha : a.length = w.length) (hb : b.length = w.length)
    (t L : Nat) (z : Int) :
    z + phase (bump w L t) a - phase (bump w L t) b =
    z + phase w a - phase w b + L * ((t:Int)*Polynomial.eval (coeffs a b) t) := by
  rw [bump,phase_plus _ _ _ _ (geom_length ..).symm,phase_plus _ _ _ _ (geom_length ..).symm,
    ← geom_eval ha hb,Int.mul_sub]
  omega

theorem phase_shrink (hp : Prime p) (hl : 0 < L) (ha : a.length = w.length)
    (hb : b.length = w.length) (ne : a ≠ b) (z : Int) :
    mass (List.range p) (fun t => hit (accepts (L*p) (bump w L t) a b z)) ≤
      w.length * hit (accepts L w a b z) := by
  by_cases h : accepts L w a b z
  · rw [hit_yes h,Nat.mul_one]
    obtain ⟨q,hq⟩ := h
    have hn : ¬ ∀ c ∈ (q :: coeffs a b), (p:Int) ∣ c := fun h =>
      ne (coeffs_equal hp (ha.trans hb.symm) (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    have he := Polynomial.roots hp _ hn
    rw [List.length_cons,coeffs,List.length_zipWith,ha,hb,Nat.min_self] at he
    apply Nat.le_trans _ (Nat.le_of_succ_le_succ he)
    apply mass_le
    intro t _
    have eq : accepts (L*p) (bump w L t) a b z ↔
        (p:Int) ∣ Polynomial.eval (q :: a.zipWith digitDiff b) t := by
      rw [accepts,bumped ha hb,hq,Int.natCast_mul,← Int.mul_add,
        Int.mul_dvd_mul_iff_left (by omega)]
      rfl
    simp [hit,eq]
  · rw [hit_no h,Nat.mul_zero]
    apply Nat.le_of_eq
    apply mass_vanish
    intro t _
    apply hit_no
    intro he
    rw [accepts,bumped ha hb,Int.natCast_mul] at he
    have e := Int.dvd_trans (Int.dvd_mul_right (L:Int) p) he
    exact h (by
      unfold accepts
      simpa using Int.dvd_sub e
        (Int.dvd_mul_right (L:Int) ((t:Int)*Polynomial.eval (coeffs a b) t)))

end MSSC
