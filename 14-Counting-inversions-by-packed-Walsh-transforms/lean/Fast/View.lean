module

public import Fast.Choose

@[expose] public section
namespace Fast.Tab

/-- Representations of parameters remain available inside every bounded loop. -/
structure View {X A : Type} (Γ : Scope X A) (q : X → Slice) where
  width : ∀ x, Γ.width x = (q x).D
  h : Form Γ (fun x => (q x).h)
  ell : Form Γ (fun x => (q x).ell)

variable {X Y A : Type} {Γ : Scope X A} {q : X → Slice}
    {n a b : X → ℕ}

namespace View
variable (v : View Γ q)
include v

theorem cap (x : X) : Γ.cap x = (q x).U := congrArg (2^·) (v.width x)

def lift (k : Form Γ n) : View k.child (fun x => q x.1) :=
  ⟨fun _ => v.width _,v.h.lift k,v.ell.lift k⟩

def pull (f : Y → X) : View (Γ.pull f) (fun y => q (f y)) :=
  ⟨fun _ => v.width _,v.h.pull f,v.ell.pull f⟩

theorem small {x : X} {i : ℕ} (e : i ≤ 64*(q x).W) : i < Γ.cap x :=
  (v.cap x).symm ▸ (q x).word_lt e

theorem bits {x : X} {i : ℕ} (e : i ≤ 64*(q x).W) : i < Γ.width x := by
  rw [v.width,Slice.D]
  have := (q x).Wp; omega

def s : Form Γ (fun x => (q x).s) :=
  v.h.pow (fun x => v.bits (by have := (q x).h_le_W; omega))

def B : Form Γ (fun x => (q x).B) :=
  v.s.mul v.s (fun x => by rw [v.cap]; exact (q x).elt_lt (Nat.le_mul_of_pos_left _ (q x).sp))

def M : Form Γ (fun x => (q x).M) :=
  v.s.mul v.B (fun x => by rw [v.cap]; exact (q x).elt_lt (le_refl _))

def piece : Form Γ (fun x => (q x).a) :=
  v.h.mul v.ell (fun x => v.small (by
    have h := ((q x).a_le_L.trans (q x).L_le_W)
    unfold Slice.a at h; omega))

def L : Form Γ (fun x => (q x).L) :=
  v.s.mul v.piece (fun x => v.small (by change (q x).L ≤ _; have := (q x).L_le_W; omega))

def W : Form Γ (fun x => (q x).W) :=
  v.M.mul v.piece (fun x => v.small (by change (q x).W ≤ _; omega))

def lanes : Form Γ (fun x => (q x).lanes) :=
  v.M.mul v.ell (fun x => v.small (by
    change (q x).lanes ≤ _
    have h := Nat.le_mul_of_pos_right (q x).lanes (q x).hp
    rw [← (q x).Wlane] at h; omega))

def d : Form Γ (fun x => (q x).d) :=
  (Form.num Γ 8).mul v.h (fun x => v.small (by have := (q x).h_le_W; omega))

def maxG : Form Γ (fun x => (q x).maxG) :=
  v.s.mul ((Form.num Γ 3).mul v.h (fun x => v.small (by have := (q x).h_le_W; omega)))
    (fun x => by rw [v.cap]; exact (q x).g_size.trans ((q x).size_lt.trans (q x).base_lt))

def s1 : Form Γ (fun x => (q x).s+1) :=
  v.s.add (Form.num Γ 1) (fun x => v.small (by have := (q x).s_le_W; have := (q x).Wp; omega))

def index (k : Form Γ n) (hk : ∀ x, n x ≤ (q x).maxG) :
    Form Γ (fun x => (q x).s+1+n x) :=
  v.s1.add k (fun x => by rw [v.cap]; exact ((q x).gate_space (hk x)).trans (q x).base_lt)

def size : Form Γ (fun x => (q x).size) := v.index v.maxG (fun _ => le_refl _)

def tw : Form Γ (fun x => (q x).tw) :=
  v.size.mul v.d (fun x => lt_trans (by
    change (q x).tw < Γ.width x
    rw [v.width]; have := (q x).tw_lt; omega) Nat.lt_two_pow_self)

def tapes : Form Γ (fun x => (q x).tapes) :=
  v.tw.pow (fun x => by rw [v.width]; have := (q x).tw_lt; omega)

def descriptions : Form Γ (fun x => (q x).descriptions) :=
  ((Form.num Γ 5).mul v.tw (fun x => by rw [v.cap]; exact (q x).tw_lt.trans Nat.lt_two_pow_self)).pow (fun x => by rw [v.width]; exact (q x).tw_lt)

def wire (z : Form Γ a) (i : Form Γ b) (hi : ∀ x, b x < (q x).size) :
    Form Γ (fun x => (q x).wire (a x) (b x)) := by
  have e (x : X) : (q x).tw < Γ.width x := by rw [v.width]; have := (q x).tw_lt; omega
  exact z.read v.d i (fun x => lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (q x).pos_size) (e x))
    (fun x => lt_of_le_of_lt (Nat.mul_le_mul_right _ (hi x).le) (e x))

def slot (z : Form Γ a) (j : ℕ) (hj : j < 5) (i : Form Γ b)
    (hi : ∀ x, b x < (q x).size) :
    Form Γ (fun x => (q x).atSlot (a x) j (b x)) := by
  have e (x : X) : 5*(q x).tw < Γ.width x := by rw [v.width]; exact (q x).tw_lt
  let u := z.read v.tw (Form.num Γ j (by omega)) (fun x => by have := e x; omega)
    (fun x => (Nat.mul_le_mul_right _ hj.le).trans_lt (e x))
  exact v.wire u i hi

end View

structure FieldView {X A : Type} (Γ : Scope X A) (q : X → Modulus) where
  v : View Γ (fun x => (q x).toSlice)
  p : Form Γ (fun x => (q x).p)

namespace FieldView
variable {q : X → Modulus} (v : FieldView Γ q)

def lift (k : Form Γ n) : FieldView k.child (fun x => q x.1) :=
  ⟨v.v.lift k,v.p.lift k⟩

def pull (f : Y → X) : FieldView (Γ.pull f) (fun y => q (f y)) :=
  ⟨v.v.pull f,v.p.pull f⟩

end FieldView
end Fast.Tab
