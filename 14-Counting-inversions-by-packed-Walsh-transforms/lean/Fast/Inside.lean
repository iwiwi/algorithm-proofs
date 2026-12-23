module

public import Fast.Local

@[expose] public section
namespace Fast.Tab
open Inv

/-- Count earlier/later pairs among exactly n fields. -/
def inside (h z n : ℕ) := ∑ i : Fin n, ∑ j : Fin n,
  ind (i.val < j.val ∧ get h z j.val < get h z i.val)

theorem inside_le (h z n : ℕ) : inside h z n ≤ n*n := by
  apply (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => ind_le _))).trans
  simp

theorem inside_step (h z n : ℕ) :
    inside h z (n+1) = countLt h (z/2^h) n (z%2^h) + inside h (z/2^h) n := by
  unfold inside countLt
  rw [Fin.sum_univ_succ]
  conv =>
    lhs
    lhs
    rw [Fin.sum_univ_succ]
  congr 1
  · simp [get_succ, ind]
  apply Fintype.sum_congr
  intro i
  rw [Fin.sum_univ_succ]
  simp [get_succ, ind]

theorem countLt_list {h : ℕ} {xs : List ℕ} (hx : Digits (2^h) xs) (x : ℕ) :
    countLt h (enc h xs) xs.length x = xs.countP (fun y => decide (y < x)) := by
  induction xs with
  | nil => simp [countLt]
  | cons y ys ih =>
    rw [List.length_cons,countLt_succ,← get_zero,get_enc_head _ _ _ hx.of_cons.1,
      enc_tail _ _ _ hx.of_cons.1,ih hx.of_cons.2,List.countP_cons]
    simp [ind,Nat.add_comm]

theorem inside_enc {h : ℕ} {xs : List ℕ} (hx : Digits (2^h) xs) :
    inside h (enc h xs) xs.length = count xs := by
  induction xs with
  | nil => simp [inside,count,pairs]
  | cons x xs ih =>
    rw [List.length_cons,inside_step,← get_zero,get_enc_head _ _ _ hx.of_cons.1,
      enc_tail _ _ _ hx.of_cons.1,ih hx.of_cons.2,countLt_list hx.of_cons.2]
    rfl

namespace View
variable {X A : Type} {Γ : Scope X A} {q : X → Slice} {x n d : X → ℕ} (v : View Γ q)

def digitAt (w : Form Γ d) (z : Form Γ x) (i : Form Γ n)
    (hw : ∀ t, d t ≤ 3*(q t).h) (hi : ∀ t, n t < (q t).M) :
    Form Γ (fun t => get (d t) (x t) (n t)) :=
  z.read w i (fun t => v.bits (by have := (q t).h_le_W; have := hw t; omega))
    (fun t => v.bits (by
      have e := Nat.mul_le_mul (hi t).le (hw t)
      rw [Nat.mul_left_comm] at e
      have := (q t).Mtags; omega))

def inside (w : Form Γ d) (z : Form Γ x) (hw : ∀ t, d t ≤ 3*(q t).h) :
    Form Γ (fun t => Tab.inside (d t) (x t) (q t).M) := by
  let n := v.M
  let k := v.lift n
  let a := k.digitAt (w.lift n) (z.lift n) n.idx (fun t => hw t.1) (fun t => t.2.isLt)
  let m := k.M
  let b := (k.lift m).digitAt ((w.lift n).lift m) ((z.lift n).lift m) m.idx
    (fun t => hw t.1.1) (fun t => t.2.isLt)
  let c := ((n.idx.lift m).test m.idx).both (b.test (a.lift m))
  exact n.sum (m.count c) (fun t => by
    rw [v.cap]
    exact (inside_le (d t) (x t) (q t).M).trans_lt ((q t).small_mul (q t).M_lt_base.le (q t).M_lt_base.le))

end View

def short : Guard := fun t => t.x ≤ 3*t.q.h

def localCount : Recipe short (fun t => inside t.x t.y t.q.M) :=
  (modulus _).v.inside (arg1 _) (arg2 _) (fun t => t.property)

end Fast.Tab
