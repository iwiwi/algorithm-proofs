module

public import Convolution.Header.Scan

@[expose] public section
set_option autoImplicit false

/-! Recover both size parameters from the arrays. The bit bound of
two all-zero lists is zero. The sign is handled separately. -/

namespace MSSC.Header

def width (m : Nat) := if m = 0 then 0 else m.log2 + 1

theorem valid (m : Nat) : m < 2^width m := by
  unfold width
  split
  · subst m; decide
  · exact Nat.lt_log2_self

theorem least {m b : Nat} (p : m < 2^b) : width m ≤ b := by
  unfold width
  split
  · exact Nat.zero_le _
  · exact (Nat.log2_lt ‹m ≠ 0›).mpr p

def maximum := binary (.seq (.atom .fst) scan) (.seq (.atom .snd) scan) (.compute .max)

def cap (f g : List Int) := max (magnitude f) (magnitude g)

theorem computed {n b : Nat} {f g : List Int} (hf : f.length = 2^n)
    (hg : g.length = 2^n) (fu : ∀ v ∈ f, Int.natAbs v < 2^b)
    (gu : ∀ v ∈ g, Int.natAbs v < 2^b) :
    Time maximum (.pair (array f) (array g)) (.signed (cap f g))
      ((2^n+1)*(300*(b+1))) := by
  have ha : Time (.seq (.atom .fst) scan) (.pair (array f) (array g))
      (.signed (magnitude f)) (2 + ((f.length+1)*(128*(b+1))) + 1) :=
    .seq (atOp _ .fst) (scanned fu) (Nat.le_refl _)
  have hb : Time (.seq (.atom .snd) scan) (.pair (array f) (array g))
      (.signed (magnitude g)) (2 + ((g.length+1)*(128*(b+1))) + 1) :=
    .seq (atOp _ .snd) (scanned gu) (Nat.le_refl _)
  have h := doBoth ha hb (.compute .max)
  have he : max (magnitude f : Int) (magnitude g : Int) = (cap f g : Int) := by
    rw [Int.max_def,cap,Nat.max_def]; split <;> split <;> omega
  simp only [Instruction.act, Instruction.charge, Datum.fst, Datum.snd, Datum.integer,
    Arithmetic.apply, Arithmetic.cost, he, Int.natAbs_natCast, hf, hg] at h
  apply h.weaken
  have h₀ := size (smaller fu)
  have h₁ := size (smaller gu)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm (2^n)]
  omega

/-- Evaluate the binary logarithm at positive arguments, returning zero at zero. -/
def binaryLog := applyOp (binary (applyOp (.atom .bitSize) .cast) (.atom (.lit 2))
  (.compute .sub)) .toNat

theorem logarithm (a : Nat) :
    Time binaryLog (.num a) (.num a.log2) (10*(bits a+1)) := by
  have h₀ := doOp (atOp (.num a) .bitSize) .cast
  have h₁ := doBoth h₀ (atOp _ (.lit 2)) (.compute .sub)
  have h := doOp h₁ .toNat
  have h₂ : (bits a : Int)-2 = (a.log2 : Int) := by unfold bits; omega
  simp only [Instruction.act,Instruction.charge,Datum.natural,Datum.fst,Datum.snd,
    Datum.integer,Arithmetic.apply,Arithmetic.cost,h₂,Int.toNat_natCast,Int.natAbs_natCast] at h
  apply h.weaken
  have h₃ : bits (bits a) ≤ bits a + 2 := Nat.add_le_add_right (Nat.log2_le_self _) _
  have h₄ : bits a.log2 ≤ bits a := bits_mono (Nat.log2_le_self _)
  have h₅ : bits (2:Int).natAbs = 3 := by decide
  unfold bits at *
  omega

def bitCount : Program :=
  let d := .seq (.atom .toNat) binaryLog
  let nonzero := binary (.atom (.lit 1)) (.atom .copy) (.compute .le)
  applyOp (binary (applyOp d .cast) nonzero (.compute .add)) .toNat

theorem counted {a b : Nat} (ha : a < 2^b) :
    Time bitCount (.signed a) (.num (width a)) (120*(b+1)) := by
  have h₀ : Time (.seq (.atom .toNat) binaryLog) (.signed a) (.num a.log2)
      ((bits a+1)+10*(bits a+1)+1) := by
    have h := atOp (.signed a) .toNat
    simp only [Instruction.act,Instruction.charge,Datum.integer,Int.toNat_natCast,Int.natAbs_natCast] at h
    exact .seq h (logarithm a) (Nat.le_refl _)
  have h₁ := doBoth (atOp (.signed a) (.lit 1)) (atOp _ .copy) (.compute .le)
  change Time _ (.signed a) (.signed (if (1:Int) ≤ a then 1 else 0))
    (2+2+1+(bits (1:Int).natAbs + bits a+1)+1) at h₁
  have h := doOp (doBoth (doOp h₀ .cast) h₁ (.compute .add)) .toNat
  have h₂ : (a.log2:Int)+(if (1:Int) ≤ a then 1 else 0) = (width a : Int) := by
    unfold width
    by_cases he : a = 0
    · subst a; decide
    · rw [ite_eq_right he, ite_eq_left (show (1:Int) ≤ a by omega)]; omega
  simp only [Instruction.act,Instruction.charge,Datum.natural,Datum.fst,Datum.snd,
    Datum.integer,Arithmetic.apply,Arithmetic.cost,Int.natAbs_natCast] at h
  rw [h₂, Int.toNat_natCast, Int.natAbs_natCast] at h
  apply h.weaken
  have h₃ := bits_mono (Nat.log2_le_self a)
  have h₄ := size ha
  have h₅ : bits (width a) ≤ b+2 :=
    Nat.add_le_add_right (Nat.le_trans (Nat.log2_le_self _) (least ha)) _
  have h₆ : bits (1:Int).natAbs = 2 := by decide
  have h₇ : bits (if (1:Int) ≤ a then (1:Int) else 0).natAbs = 2 := by split <;> decide
  omega

def dim : Program := .seq (applyOp (.atom .fst) .length) binaryLog

theorem of_length {n : Nat} {f g : List Int} (hf : f.length = 2^n) :
    Time dim (.pair (array f) (array g)) (.num n) (2^n + 10*(n+3)+6) := by
  have hl := doOp (atOp (Datum.pair (array f) (array g)) .fst) .length
  simp only [Instruction.act,Instruction.charge,Datum.fst,array,Datum.get_items,List.length_map,hf] at hl
  have h := logarithm (2^n)
  rw [bits,Nat.log2_two_pow] at h
  apply Run.seq hl h
  simp only [Meter.link]; omega

end MSSC.Header
