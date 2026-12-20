module

public import DynamicLIS.MachineRun

@[expose] public section

/-! Rules for compiling a structured construction to the comparison machine. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

def Code.getL (a : Code) : Code := .thenDo a (.op .left)
def Code.getR (a : Code) : Code := .thenDo a (.op .right)
def Code.test (a : Code) : Code := .thenDo a (.op .isPair)
def Code.bin (o : Op) (a b : Code) : Code := .thenDo (.pair a b) (.op o)
def Code.sum (a b : Code) : Code := .bin .add a b
def Code.diff (a b : Code) : Code := .bin .sub a b
def Code.le (a b : Code) : Code := .bin .le a b
def Code.lt (a b : Code) : Code := .bin .lt a b
def Code.eq (a b : Code) : Code := .bin .eq a b
def Code.copy : Code := .op .copy
def Code.zero : Code := .op .zero
def Code.one : Code := .op .one

variable {K : Type} {W t u i j : Nat} {self a b c : Code} {x y z : Value K}

def Value.nat (n : Nat) : Value K := .num n

@[simp] theorem Value.fits_nat : Fits W (Value.nat i : Value K) ↔ i ≤ W := by
  simp [Fits,nat]

@[simp] theorem Value.truth_bool (d : Bool) : (ofBool (K := K) d).truth = d := by
  cases d <;> rfl

theorem Value.bool_word (hw : 0<W) (d : Bool) : (ofBool (K := K) d).word W := by
  cases d <;> simp [word,ofBool] <;> omega

variable [LT K] [DecidableLT K]

theorem Runs.atom (o : Op) (h : o.guard W x) :
    Runs W self (.op o) x (o.apply x) 1 := ⟨_,.op o h,Nat.le_refl _⟩

theorem Runs.fix (h : Runs W a a x y t) : Runs W self (.fix a) x y (t+1) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨_,.fix hk,by omega⟩

theorem Runs.again (h : Runs W self self x y t) :
    Runs W self .again x y (t+1) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨_,.again hk,by omega⟩

theorem Runs.call (ha : Runs W self a x y t) (hb : Runs W self self y z u) :
    Runs W self (.thenDo a .again) x z (t+(u+1)+2) := ha.seq hb.again

theorem Runs.copy : Runs W self .copy x x 1 := .atom .copy trivial

theorem Runs.zero : Runs W self .zero x (.nat 0) 1 :=
  .atom .zero (Nat.zero_le W)

theorem Runs.one (hw : 0<W) : Runs W self .one x (.nat 1) 1 :=
  .atom .one hw

theorem Runs.getL (h : Runs W self a x (.pair y z) t) :
    Runs W self a.getL x y (t+3) := h.seq (.atom .left trivial)

theorem Runs.getR (h : Runs W self a x (.pair y z) t) :
    Runs W self a.getR x z (t+3) := h.seq (.atom .right trivial)

theorem Runs.left : Runs W self (.op .left) (.pair y z) y 1 := .atom .left trivial
theorem Runs.right : Runs W self (.op .right) (.pair y z) z 1 := .atom .right trivial

theorem Runs.test_pair (h : Runs W self a x (.pair y z) t) (hw : 0<W) :
    Runs W self a.test x (.ofBool true) (t+3) := h.seq (.atom .isPair hw)

theorem Runs.test_num {d : Int} (h : Runs W self a x (.num d) t) :
    Runs W self a.test x (.ofBool false) (t+3) := h.seq (.atom .isPair (Nat.zero_le W))

theorem Runs.hit (h : Runs W self a x (.ofBool true) t)
    (hb : Runs W self b x y u) : Runs W self (.branch a b c) x y (t+u+2) :=
  h.yes rfl hb

theorem Runs.miss (h : Runs W self a x (.ofBool false) t)
    (hc : Runs W self c x y u) : Runs W self (.branch a b c) x y (t+u+2) :=
  h.no rfl hc

theorem Runs.bin (ha : Runs W self a x y t) (hb : Runs W self b x z u) (o : Op)
    (hw : o.guard W (.pair y z)) :
    Runs W self (.bin o a b) x (o.apply (.pair y z)) (t+u+6) :=
  (ha.pair hb).seq (.atom o hw)

theorem Runs.sum (ha : Runs W self a x (.nat i) t) (hb : Runs W self b x (.nat j) u)
    (hw : i+j ≤ W) : Runs W self (.sum a b) x (.nat (i+j)) (t+u+6) := by
  have h : (Op.add.guard W (.pair (.nat i) (.nat j) : Value K)) := by
    simp only [Op.guard,Op.apply,Value.nat,Value.word]; omega
  simpa [Code.sum,Op.apply,Value.nat] using ha.bin hb .add h

theorem Runs.diff (ha : Runs W self a x (.nat i) t) (hb : Runs W self b x (.nat j) u)
    (hji : j≤i) (hw : i≤W) :
    Runs W self (.diff a b) x (.nat (i-j)) (t+u+6) := by
  have h : (Op.sub.guard W (.pair (.nat i) (.nat j) : Value K)) := by
    simp only [Op.guard,Op.apply,Value.nat,Value.word]; omega
  simpa [Code.diff,Op.apply,Value.nat,Int.ofNat_sub hji] using ha.bin hb .sub h

theorem Runs.le (ha : Runs W self a x (.nat i) t) (hb : Runs W self b x (.nat j) u)
    (hw : 0<W) :
    Runs W self (.le a b) x (.ofBool (decide (i≤j))) (t+u+6) := by
  have he : ((i : Int) ≤ j) ↔ i ≤ j := by omega
  simpa [Code.le,Op.apply,Value.nat,he] using
    ha.bin hb .le (Value.bool_word (K := K) hw (decide ((i : Int) ≤ j)))

theorem Runs.lt (ha : Runs W self a x (.nat i) t) (hb : Runs W self b x (.nat j) u)
    (hw : 0<W) :
    Runs W self (.lt a b) x (.ofBool (decide (i<j))) (t+u+6) := by
  have he : ((i : Int) < j) ↔ i < j := by omega
  simpa [Code.lt,Op.apply,Value.nat,he] using
    ha.bin hb .lt (Value.bool_word (K := K) hw (decide ((i : Int) < j)))

theorem Runs.eq (ha : Runs W self a x (.nat i) t) (hb : Runs W self b x (.nat j) u)
    (hw : 0<W) :
    Runs W self (.eq a b) x (.ofBool (decide (i=j))) (t+u+6) := by
  have he : ((i : Int) = j) ↔ i = j := by omega
  simpa [Code.eq,Op.apply,Value.nat,he] using
    ha.bin hb .eq (Value.bool_word (K := K) hw (decide ((i : Int) = j)))

theorem Runs.lessKey {k l : K} (ha : Runs W self a x (.key k) t)
    (hb : Runs W self b x (.key l) u) (hw : 0<W) :
    Runs W self (.bin .lessKey a b) x (.ofBool (decide (k<l))) (t+u+6) :=
  ha.bin hb .lessKey (Value.bool_word (K := K) hw _)

end DynamicLIS.Machine
