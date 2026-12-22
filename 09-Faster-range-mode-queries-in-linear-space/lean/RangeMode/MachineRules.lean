module

public import RangeMode.MachineProgram

@[expose] public section

namespace RangeMode.Machine
open RAM

abbrev R := Exp.reg
abbrev W := Exp.read
abbrev K := Exp.lit
instance : Add Exp := ⟨Exp.calc .add⟩
instance : Sub Exp := ⟨Exp.calc .sub⟩
instance : Mul Exp := ⟨Exp.calc .mul⟩
instance : Div Exp := ⟨Exp.calc .div⟩
instance : Mod Exp := ⟨Exp.calc .rem⟩
infixr:65 " ;;ₘ " => Cmd.seq

def Good (M : Nat) (r m : Tape) (e : Exp) (z : Nat) :=
  e.ok M r m ∧ e.val r m = z

theorem assign {M r m e i z} (h : Good M r m e z) :
    Exec M (.set i e) r m (put r i z) m 1 := by
  rw [← h.2]
  exact .set h.1

theorem store {M r m a e i z} (h : Good M r m a i ∧ i < M ∧ Good M r m e z) :
    Exec M (.write a e) r m r (put m i z) 1 := by
  obtain ⟨⟨ha,rfl⟩,hi,he,rfl⟩ := h
  exact .write ha hi he

def LEtest (M : Nat) (r m : Tape) (x y : Exp) :=
  x.ok M r m ∧ y.ok M r m ∧ x.val r m ≤ y.val r m

def LTtest (M : Nat) (r m : Tape) (x y : Exp) :=
  x.ok M r m ∧ y.ok M r m ∧ x.val r m < y.val r m

theorem takeYes {M r m x y c d u v t} (h : LEtest M r m x y)
    (hc : Exec M c r m u v t) : Exec M (.cond x y c d) r m u v (1+t) :=
  .yes h.1 h.2.1 h.2.2 hc

theorem takeNo {M r m x y c d u v t} (h : LTtest M r m y x)
    (hd : Exec M d r m u v t) : Exec M (.cond x y c d) r m u v (1+t) :=
  .no h.2.1 h.1 h.2.2 hd

theorem last {M r m x y c} (h : LEtest M r m y x) :
    Exec M (.loop x y c) r m r m 1 := .done h.2.1 h.1 h.2.2

theorem again {M r m x y c a b u v t k} (h : LTtest M r m x y)
    (hc : Exec M c r m a b t) (hd : Exec M (.loop x y c) a b u v k) :
    Exec M (.loop x y c) r m u v (1+t+k) :=
  .more h.1 h.2.1 h.2.2 hc hd

/-- Preserve the first j registers. -/
def Keep (j : Nat) (r u : Tape) := ∀ i, i < j → u i = r i

theorem Keep.self (r : Tape) (j : Nat) : Keep j r r := fun _ _ => rfl

theorem Keep.short {r u j} (h : Keep j r u) {k} (hk : k ≤ j) : Keep k r u :=
  fun i hi => h i (by omega)

theorem Keep.chain {r u v j k} (h : Keep j r u) (g : Keep k u v) (hk : j ≤ k := by decide) :
    Keep j r v := fun i hi => (g i (by omega)).trans (h i hi)

theorem Keep.edit {r u j} (h : Keep j r u) (k x : Nat) (hk : j ≤ k := by decide) :
    Keep j r (put u k x) := by
  intro i hi
  rw [put, ite_eq_right (show i ≠ k by omega), h i hi]

theorem Keep.eq {r u j} (h : Keep j r u) (i : Nat) (hi : i < j := by decide) :
    u i = r i := h i hi

theorem Exp.add_eq (x y : Exp) : x+y = .calc .add x y := rfl
theorem Exp.mul_eq (x y : Exp) : x*y = .calc .mul x y := rfl
theorem Exp.sub_eq (x y : Exp) : x-y = .calc .sub x y := rfl
theorem Exp.div_eq (x y : Exp) : x/y = .calc .div x y := rfl
theorem Exp.rem_eq (x y : Exp) : x%y = .calc .rem x y := rfl

macro "msimp" : tactic =>
  `(tactic| simp [Good,LEtest,LTtest,Exp.ok,Exp.val,R,W,K,
    Exp.add_eq,Exp.mul_eq,Exp.sub_eq,Exp.div_eq,Exp.rem_eq,Bin.good,Bin.value,put, *])

end RangeMode.Machine
