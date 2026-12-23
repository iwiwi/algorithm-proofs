module

public import Fast.Prime

@[expose] public section
namespace Fast.Tab

variable {X A : Type} {Γ : Scope X A} {q : X → Slice}
    {a b i j l r u w : X → ℕ}

def View.bit (v : View Γ q) (x : Form Γ a) (k : Form Γ i)
    (hi : ∀ y, i y < (q y).h) : Form Γ (fun y => Tab.bit (a y) (i y)) :=
  x.read (Form.num Γ 1) k (fun y => by have := Γ.enough y; omega)
    (fun y => v.bits (by rw [mul_one]; have := hi y; have := (q y).h_le_W; omega))

def View.xor (v : View Γ q) (x : Form Γ a) (y : Form Γ b)
    (hx : ∀ z, a z < (q z).s) (hy : ∀ z, b z < (q z).s) :
    Form Γ (fun z => a z ^^^ b z) := by
  let t := v.lift v.h
  let c := t.bit (x.lift v.h) v.h.idx (fun i => i.2.isLt)
  let d := t.bit (y.lift v.h) v.h.idx (fun i => i.2.isLt)
  let g := (c.add d (fun i => by
    have := v.h.child.lower i
    have := bit_le (a i.1) i.2.val
    have := bit_le (b i.1) i.2.val
    omega)).rem (Form.num _ 2) (fun _ => by decide)
  have h (z : X) : (q z).h*1 < Γ.width z := v.bits (by have := (q z).h_le_W; omega)
  apply (v.h.joined (Form.num Γ 1) g h (fun _ => Nat.mod_lt _ (by decide))).eq
  intro z
  simp only [← bit_xor]
  exact join_get (n:=(q z).h) (d:=1) (by rw [mul_one]; exact Nat.xor_lt_two_pow (hx z) (hy z))

namespace FieldView
variable {q : X → Modulus} (v : FieldView Γ q)

def parity (x : Form Γ a) (y : Form Γ b) :
    Form Γ (fun z => Tab.parity (q z).h (a z) (b z)) := by
  let n := v.v.h
  let u := v.v.lift n
  let l := u.bit (x.lift n) n.idx (fun i => i.2.isLt)
  let r := u.bit (y.lift n) n.idx (fun i => i.2.isLt)
  have h (i : Fiber (fun z => (q z).h)) :
      bit (a i.1) i.2.val * bit (b i.1) i.2.val ≤ 1 :=
    Nat.mul_le_mul (show bit (a i.1) i.2.val ≤ 1 by have := bit_le (a i.1) i.2.val; omega)
      (show bit (b i.1) i.2.val ≤ 1 by have := bit_le (b i.1) i.2.val; omega)
  let t := l.mul r (fun i => (h i).trans_lt (by have := n.child.lower i; omega))
  exact (n.sum t (fun x => lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => h ⟨x,i⟩))
    (by simpa using n.lt x))).rem (Form.num _ 2) (fun _ => by decide)

def sign (x : Form Γ a) (y : Form Γ b) :
    Form Γ (fun z => Tab.sign (q z).h (q z).p (a z) (b z)) :=
  let k := (v.p.sub (Form.num _ 2)).mul (v.parity x y)
    (fun z => by
      have he := sign_lt (q z).prime.le (q z).h (a z) (b z)
      unfold Tab.sign at he
      have := v.p.lt z; omega)
  (Form.num _ 1).add k (fun z => (sign_lt (q z).prime.le _ _ _).trans (v.p.lt z))

def inputAt (x : Form Γ a) (k : Form Γ i) (h : ∀ z, i z < (q z).s) :
    Form Γ (fun z => (q z).inputAt (a z) (i z)) :=
  (v.v.wire x k (fun z => (h z).trans (q z).s_size)).rem v.p (fun z => (q z).pp)

theorem pair_bound (q : Slice) :
    q.base*q.base+q.base*q.base < q.U := by
  have h : 2 ≤ q.base := by have := (q.big.trans q.s_le_M).trans q.M_lt_base.le; omega
  apply lt_of_le_of_lt _ q.base4
  rw [← two_mul,← sq,show 4=2+2 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (by nlinarith)

def combine (ca : Form Γ a) (cb : Form Γ b) (x : Form Γ u) (y : Form Γ w)
    (ha : ∀ z, a z ≤ (q z).base) (hb : ∀ z, b z ≤ (q z).base)
    (hx : ∀ z, u z ≤ (q z).base) (hy : ∀ z, w z ≤ (q z).base) :
    Form Γ (fun z => (q z).gate (a z) (b z) (u z) (w z)) :=
  let l := ca.mul x (fun z => by rw [v.v.cap]; exact (q z).small_mul (ha z) (hx z))
  let r := cb.mul y (fun z => by rw [v.v.cap]; exact (q z).small_mul (hb z) (hy z))
  (l.add r (fun z => by
    rw [v.v.cap]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul (ha z) (hx z))
      (Nat.mul_le_mul (hb z) (hy z))) (pair_bound (q z).toSlice))).rem v.p (fun z => (q z).pp)

def resultAt (x : Form Γ a) (k : Form Γ i) :
    Form Γ (fun z => (q z).resultAt (a z) (i z)) := by
  let n := v.v.s
  let t := v.lift n
  let l := t.sign (k.lift n) n.idx
  let r := t.inputAt (x.lift n) n.idx (fun z => z.2.isLt)
  have hl (z : Fiber (fun y => (q y).s)) :=
    (sign_lt (q z.1).prime.le (q z.1).h (i z.1) z.2.val).trans (q z.1).pbase
  have hr (z : Fiber (fun y => (q y).s)) :
      (q z.1).inputAt (a z.1) z.2.val < (q z.1).base :=
    lt_trans (Nat.mod_lt _ (q z.1).pp) (q z.1).pbase
  let p := l.mul r (fun z => by
    rw [t.v.cap]
    exact (q z.1).small_mul (hl z).le (hr z).le)
  refine (n.sum p ?_).rem v.p (fun z => (q z).pp)
  intro z
  rw [v.v.cap]
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ =>
    Nat.mul_le_mul (hl ⟨z,j⟩).le (hr ⟨z,j⟩).le))
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have e := ((q z).s_le_M.trans_lt (q z).M_lt_base).le
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ e)
  rw [show (q z).base*((q z).base*(q z).base)=(q z).base^3 by ring]
  exact (Nat.pow_le_pow_right (show 0 < (q z).base from Nat.pow_pos (by decide)) (by decide : 3 ≤ 4)).trans_lt (q z).base4

end FieldView
end Fast.Tab
