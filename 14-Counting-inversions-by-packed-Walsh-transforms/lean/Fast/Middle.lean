module

public import Fast.Segments

@[expose] public section
namespace Fast.Tab

namespace Slice
variable (q : Slice)

theorem Mtags : q.M*q.h ≤ q.W := Nat.mul_le_mul_left _ q.h_le_a
theorem Btags : q.B*q.h ≤ q.W :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left q.B q.sp)).trans q.Mtags

theorem Wcap : 2^q.W < q.U := q.cap_lt (by omega)

theorem bound_E {m i : ℕ} (e : m*i ≤ q.W) : 2^(m*i) ≤ 2^q.W :=
  Nat.pow_le_pow_right (by decide) e

theorem data_le : q.M ≤ 2^q.W := q.M_le_W.trans (Nat.lt_two_pow_self.le)

theorem panel_le (z y d : ℕ) : panel q.h q.a z y q.M d ≤ 2^(3*q.W) := by
  have h (i : Fin q.M) :
      2^(countEq q.h z i.val d*q.a)*(ind (get q.h z i.val = d)*get q.a y i.val) ≤
        2^q.W * (1 * 2^q.W) := by
    apply Nat.mul_le_mul
    · exact q.bound_E (Nat.mul_le_mul_right _ ((count_le _ _ _ _).1.trans i.isLt.le))
    exact Nat.mul_le_mul (ind_le _) ((get_lt _ _ _).le.trans
      (Nat.pow_le_pow_right (by decide) (q.a_le_L.trans q.L_le_W)))
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [show 3*q.W=q.W+(q.W+q.W) by omega,pow_add,pow_add]
  simpa using Nat.mul_le_mul_right (2^q.W*2^q.W) q.data_le

theorem permute_le (z y : ℕ) : permute q.h q.a z y q.M q.s < q.U := by
  have h (d : Fin q.s) : 2^(countLt q.h z q.M d.val*q.a)*panel q.h q.a z y q.M d.val ≤
      2^q.W*2^(3*q.W) :=
    Nat.mul_le_mul (q.bound_E (Nat.mul_le_mul_right _ (count_le _ _ _ _).2)) (q.panel_le _ _ _)
  apply lt_of_le_of_lt _ (q.cap_lt (a:=5*q.W) (by omega))
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [show 5*q.W=q.W+(q.W+3*q.W) by omega,pow_add,pow_add]
  simpa using Nat.mul_le_mul_right (2^q.W*2^(3*q.W)) (q.s_le_M.trans q.data_le)

end Slice

namespace View
theorem subSum {s t : ℕ} {f : Fin s → ℕ} (h : ∑ i, f i < t) (j : Fin s) : f j < t :=
  lt_of_le_of_lt (Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) h

variable {X A : Type} {Γ : Scope X A} {q : X → Slice} {x y n d : X → ℕ} (v : View Γ q)

def tagAt (z : Form Γ x) (i : Form Γ n) (hi : ∀ t, n t < (q t).M) :
    Form Γ (fun t => get (q t).h (x t) (n t)) :=
  v.plain z i (fun t => (hi t).trans_le (Nat.le_mul_of_pos_right _ (q t).ep))

def cnt (z : Form Γ x) (l : Form Γ n) (k : Form Γ d) (hl : ∀ t, n t ≤ (q t).M) :
    Form Γ (fun t => countEq (q t).h (x t) (n t) (d t)) :=
  l.count (((v.lift l).tagAt (z.lift l) l.idx (fun t => t.2.isLt.trans_le (hl t.1))).same (k.lift l))

def offset (z : Form Γ x) (k : Form Γ d) :
    Form Γ (fun t => countLt (q t).h (x t) (q t).M (d t)) :=
  let l := v.M
  l.count (((v.lift l).tagAt (z.lift l) l.idx (fun t => t.2.isLt)).test (k.lift l))

def weight (i : Form Γ n) (hi : ∀ t, n t ≤ (q t).M) :
    Form Γ (fun t => 2^(n t*(q t).a)) := by
  have e (t : X) : n t*(q t).a < Γ.width t := v.bits (by
    have h : n t*(q t).a ≤ (q t).W := Nat.mul_le_mul_right _ (hi t)
    omega)
  exact (i.mul v.piece (fun t => (e t).trans Nat.lt_two_pow_self)).pow e

def chip (u : Form Γ y) (i : Form Γ n) (hi : ∀ t, n t < (q t).M) :
    Form Γ (fun t => get (q t).a (y t) (n t)) :=
  u.read v.piece i (fun t => v.bits (by have := (q t).a_le_L.trans (q t).L_le_W; omega))
    (fun t => v.bits (by
      have h : n t*(q t).a ≤ (q t).W := Nat.mul_le_mul_right _ (hi t).le
      omega))

def group (z : Form Γ x) (u : Form Γ y) (k : Form Γ d) :
    Form Γ (fun t => panel (q t).h (q t).a (x t) (y t) (q t).M (d t)) := by
  let l := v.M
  let b := v.lift l
  let c := b.cnt (z.lift l) l.idx (k.lift l) (fun t => t.2.isLt.le)
  let a := b.weight c (fun t => (count_le _ _ _ _).1.trans t.2.isLt.le)
  let e := (b.tagAt (z.lift l) l.idx (fun t => t.2.isLt)).same (k.lift l)
  let r := (b.chip (u.lift l) l.idx (fun t => t.2.isLt)).active e
  have h (t : X) : panel (q t).h (q t).a (x t) (y t) (q t).M (d t) < Γ.cap t := by
    rw [v.cap]
    exact ((q t).panel_le _ _ _).trans_lt ((q t).cap_lt (by omega))
  refine l.sum (a.mul r ?_) h
  intro t
  exact subSum (h t.1) t.2

def middle (z : Form Γ x) (u : Form Γ y) :
    Form Γ (fun t => permute (q t).h (q t).a (x t) (y t) (q t).M (q t).s) := by
  let l := v.s
  let b := v.lift l
  let c := b.offset (z.lift l) l.idx
  let a := b.weight c (fun t => (count_le _ _ _ _).2)
  let r := b.group (z.lift l) (u.lift l) l.idx
  have h (t : X) : permute (q t).h (q t).a (x t) (y t) (q t).M (q t).s < Γ.cap t := by
    rw [v.cap]
    exact (q t).permute_le _ _
  refine l.sum (a.mul r ?_) h
  intro t
  exact subSum (h t.1) t.2

end View

def middle : Recipe full (fun t => permute t.q.h t.q.a t.x t.y t.q.M t.q.s) :=
  (modulus _).v.middle (arg1 _) (arg2 _)

def freq : Recipe full (fun t => countEq t.q.h t.x t.q.M t.y) :=
  let v := (modulus _).v
  v.cnt (arg1 _) v.M (arg2 _) (fun _ => le_refl _)

def offset : Recipe full (fun t => countLt t.q.h t.x t.q.M t.y) :=
  (modulus _).v.offset (arg1 _) (arg2 _)

end Fast.Tab
