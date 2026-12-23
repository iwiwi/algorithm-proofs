module

public import Fast.Arithmetic
public import Fast.Expansion
public import Fast.Plain

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

def opE : Op → E → E → E
  | .div => divideE
  | .rem => remainE
  | o => E.bin o

def expr := Expansion.expr opE
def lower := Expansion.lower opE
def weight := Expansion.weight opE

variable {x y : E}

theorem plain_lit {n : ℕ} : E.plain (OfNat.ofNat n) := trivial
@[local simp] theorem plain_read {i : Bank} : (E.read i x).plain ↔ x.plain := Iff.rfl
@[local simp] theorem plain_add : (x+y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_mul : (x*y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_sub : (x-y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_pow : (pow2 x).plain ↔ x.plain := by
  change True ∧ _ ↔ _
  simp
@[local simp] theorem plain_lt : (less x y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_shr : (shr x y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_shl : (shl x y).plain ↔ x.plain ∧ y.plain := Iff.rfl
@[local simp] theorem plain_low : (low x y).plain ↔ x.plain ∧ y.plain := by
  simp [low]

theorem plain_width : widthE.plain := by simp [widthE,scratch]; trivial
theorem plain_bits : bitsE.plain := by simp [bitsE,scratch]; trivial
theorem plain_radix : radixE.plain := by simp [radixE,plain_bits]
theorem plain_prec : precE.plain := by simp [precE,plain_width]; trivial
theorem plain_scale : scaleE.plain := by simp [scaleE,plain_prec]
theorem plain_imm (n : ℕ) : (E.lit n).plain := trivial

theorem scan_plain (h : x.plain) (i : ℕ) : (scanE x i).plain := by
  induction i with
  | zero => exact plain_lit
  | succ i ih => simp [scanE,offerE,limbE,h,ih,plain_bits,plain_radix,plain_imm]; trivial

theorem approx_plain (h : x.plain) (i : ℕ) : (approxE x i).plain := by
  induction i with
  | zero =>
    simp [approxE,seedE,dropE,gainE,topE,h,plain_width,plain_radix,plain_bits,plain_prec]; trivial
  | succ i ih => simp [approxE,refineE,plain_prec,plain_scale,ih,h]; trivial

theorem divide_plain (hx : x.plain) (hy : y.plain) : (divideE x y).plain := by
  have hs : (shiftE y).plain := by simp [shiftE,plain_width,scan_plain hy]
  have hn : (normE y).plain := by simp [normE,hy,hs]
  have he : (estimateE x y).plain := by simp [estimateE,hx,hs,plain_prec,approx_plain hn]
  simp [divideE,hx,hy,he]; trivial

theorem op_plain (op : Op) (hx : x.plain) (hy : y.plain) : (opE op x y).plain := by
  have hd := divide_plain hx hy
  have hm : (remainE x y).plain := by simp [remainE,hx,hy,hd]
  cases op <;> first | exact hd | exact hm | exact ⟨hx,hy⟩

theorem address_plain (b : Bank) (h : x.plain) : (address b x).plain := ⟨h,trivial⟩

theorem expr_plain (x : E) : (expr x).plain := by
  induction x with
  | lit | reg => trivial
  | read b _ ih => exact address_plain b ih
  | bin op _ _ ih ik => exact op_plain op ih ik

theorem lower_plain (p : Code) : (lower p).plain := by
  induction p with
  | skip => trivial
  | store b i x => exact ⟨address_plain b (expr_plain i),expr_plain x⟩
  | seq _ _ h g => exact ⟨h,g⟩
  | bind _ e _ h | «repeat» _ e _ h => exact ⟨expr_plain e,h⟩
  | branch e _ _ h g => exact ⟨expr_plain e,h,g⟩

end Fast.Arith
