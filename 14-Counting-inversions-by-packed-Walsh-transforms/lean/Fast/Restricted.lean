module

public import Fast.Product
public import Fast.SquareTable

@[expose] public section
namespace Fast.Shift
open Inv Inv.RAM Fast.Arith

def opE : Op → E → E → E
  | .mul => fun e f => times e f 128
  | o => E.bin o

def expr := Expansion.expr opE
def lower := Expansion.lower opE
def weight := Expansion.weight opE
def compile (p : Code) := startup ▷ lower p

variable {e f : E}

theorem addShift_length : lengthE.addShift := ⟨trivial,trivial⟩
theorem addShift_offset : offsetE.addShift := ⟨trivial,trivial,trivial⟩
theorem addShift_top (h : e.addShift) : (shr e lengthE).addShift := ⟨h,addShift_length⟩
theorem addShift_low (h : e.addShift) : (low e lengthE).addShift :=
  ⟨h,addShift_top h,addShift_length⟩
theorem addShift_square (h : e.addShift) : (squareE e).addShift := ⟨addShift_offset,h⟩
theorem addShift_digit (he : e.addShift) (hf : f.addShift) : (digitE e f).addShift :=
  ⟨⟨⟨addShift_square (e:=e+f) ⟨he,hf⟩,addShift_square he⟩,addShift_square hf⟩,trivial⟩

theorem addShift_byDigit (he : e.addShift) (hf : f.addShift) (i : ℕ) :
    (byDigit e f i).addShift := by
  induction i generalizing e with
  | zero => trivial
  | succ i ih =>
    exact ⟨addShift_digit (addShift_low he) hf,ih (addShift_top he),addShift_length⟩

theorem addShift_times (he : e.addShift) (hf : f.addShift) (i : ℕ) :
    (times e f i).addShift := by
  induction i generalizing f with
  | zero => trivial
  | succ i ih =>
    exact ⟨addShift_byDigit he (addShift_low hf) 128,ih (addShift_top hf),addShift_length⟩

theorem addShift_op (op : Op) (he : e.addShift) (hf : f.addShift) (h :
    op ≠ .div ∧ op ≠ .rem) : (opE op e f).addShift := by
  cases op
  case mul => exact addShift_times he hf 128
  case div => simp at h
  case rem => simp at h
  all_goals exact ⟨he,hf⟩

theorem addShift_address (b : Bank) (he : e.addShift) : (address b e).addShift := ⟨he,trivial⟩

theorem addShift_expr (h : e.plain) : (expr e).addShift := by
  induction e with
  | lit | reg => trivial
  | read b _ ih => exact addShift_address b (ih h)
  | bin op x y ih ik =>
    have hs : x.plain ∧ y.plain ∧ op ≠ .div ∧ op ≠ .rem := by
      cases op <;> simp [E.plain] at h ⊢ <;> exact h
    exact addShift_op op (ih hs.1) (ik hs.2.1) hs.2.2

theorem addShift_lower {p : Code} (h : p.plain) : (lower p).addShift := by
  induction p with
  | skip => trivial
  | store b i x => exact ⟨addShift_address b (addShift_expr h.1),addShift_expr h.2⟩
  | seq _ _ ih ik => exact ⟨ih h.1,ik h.2⟩
  | bind _ e _ ih | «repeat» _ e _ ih => exact ⟨addShift_expr h.1,ih h.2⟩
  | branch e _ _ ih ik => exact ⟨addShift_expr h.1,ih h.2.1,ik h.2.2⟩

theorem startup_addShift : startup.addShift := by repeat' constructor

theorem compile_addShift {p : Code} (h : p.plain) : (compile p).addShift :=
  ⟨startup_addShift,addShift_lower h⟩

end Fast.Shift
