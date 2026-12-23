module

public import Convolution.Main

@[expose] public section
set_option autoImplicit false

/-! Read a list of signed integers and return its largest absolute
value. Both the program and the linear bit charges appear below. -/

namespace MSSC.Header

def magnitude : List Int → Nat
  | [] => 0
  | x::xs => max x.natAbs (magnitude xs)

theorem smaller {b : Nat} {xs : List Int} (h : ∀ x ∈ xs, Int.natAbs x < 2^b) :
    magnitude xs < 2^b := by
  induction xs with
  | nil => exact Nat.pow_pos (by decide)
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    rw [magnitude]
    exact Nat.max_lt.mpr ⟨h.1,ih h.2⟩

theorem below {xs : List Int} {u : Int} (hu : u ∈ xs) : u.natAbs ≤ magnitude xs := by
  induction xs with
  | nil => contradiction
  | cons v l ih =>
    rw [magnitude]
    rcases List.mem_cons.mp hu with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem size {a b : Nat} (h : a < 2^b) : bits a ≤ b+2 := by
  have hb := bits_mono (Nat.le_of_lt h)
  simpa only [bits, Nat.log2_two_pow] using hb

/-- These combinators do no folding at compile time. -/
def applyOp (p : Program) (i : Instruction) := Program.seq p (.atom i)

def binary (p q : Program) (i : Instruction) := applyOp (.pair p q) i

variable {x y z : Datum} {p q : Program} {t u : Nat}

theorem atOp (x : Datum) (i : Instruction) :
    Time (.atom i) x (i.act x) (i.charge x + 1) := .atom i (Nat.le_refl _)

theorem doOp (hp : Time p x y t) (i : Instruction) :
    Time (applyOp p i) x (i.act y) (t + (i.charge y + 1) + 1) :=
  .seq hp (atOp _ _) (Nat.le_refl _)

theorem doBoth (hp : Time p x y t) (hq : Time q x z u) (i : Instruction) :
    Time (binary p q i) x (i.act (.pair y z))
      (t+u+1+(i.charge (.pair y z)+1)+1) :=
  doOp (.pair hp hq (Nat.le_refl _)) i

/-- A nonempty list has one child, its tail. -/
def next : Program := .seq (.pair (.atom .copy) (.atom .empty))
  (.test (.atom .nil) (binary (.atom .tail) (.atom .nil) .cons))

theorem stop : Time next .nil .nil 9 :=
  .seq (.pair (atOp _ .copy) (atOp _ .empty) (Nat.le_refl _))
    (.yes (.atom .nil (Nat.le_refl _)) (Nat.le_refl _)) (Nat.le_refl _)

theorem descend (u l : Datum) : Time next (.cons u l) (.cons l .nil) 15 :=
  .seq (.pair (atOp _ .copy) (atOp _ .empty) (Nat.le_refl _))
    (.no (doBoth (atOp _ .tail) (atOp _ .nil) .cons) (Nat.le_refl _)) (Nat.le_refl _)

def first (i : Instruction) := binary (.atom i) (.atom (.lit 0)) .head

/-- Combine the head magnitude with the answer for the tail. -/
def join : Program :=
  let a := first .fst
  let neg := binary (.atom (.lit 0)) a (.compute .sub)
  binary (binary a neg (.compute .max)) (first .snd) (.compute .max)

theorem firstRun (x : Datum) (i : Instruction) (h : i.charge x = 1) :
    Time (first i) x (Datum.head (.signed 0) (i.act x)) 8 := by
  have ha := atOp x i
  rw [h] at ha
  exact doBoth ha (atOp _ (.lit 0)) .head

theorem joined {v : Int} {a b : Nat}
    (h : Datum.head (.signed 0) x.fst = .signed v)
    (g : Datum.head (.signed 0) x.snd = .signed a)
    (hv : v.natAbs < 2^b) (ha : a < 2^b) :
    Time join x (.signed (↑(max v.natAbs a) : Int)) (100*(b+1)) := by
  have h₀ : Time (first .fst) x (.signed v) 8 := by
    rw [←h]
    exact firstRun x .fst rfl
  have h₁ : Time (first .snd) x (.signed a) 8 := by
    rw [←g]
    exact firstRun x .snd rfl
  have hn := doBoth (atOp x (.lit 0)) h₀ (.compute .sub)
  have hm := doBoth h₀ hn (.compute .max)
  have ht := doBoth hm h₁ (.compute .max)
  have he : max v (-v) = (v.natAbs:Int) := by rw [Int.max_def]; split <;> omega
  have hi : max (v.natAbs:Int) (a:Int) = (↑(max v.natAbs a) : Int) := by
    rw [Int.max_def,Nat.max_def]; split <;> split <;> omega
  simp only [Instruction.act,Instruction.charge,Datum.fst,Datum.snd,Datum.integer,
    Arithmetic.apply,Arithmetic.cost,he,hi,Int.natAbs_natCast,Int.zero_sub,
    Int.natAbs_neg,Int.natAbs_zero] at ht
  apply ht.weaken
  have hj := size hv
  have hk := size ha
  have : bits 0 = 2 := by decide
  omega

def scan := Program.tree next join

theorem scanned {b : Nat} {l : List Int} (h : ∀ v ∈ l, Int.natAbs v < 2^b) :
    Time scan (array l) (.signed (magnitude l)) ((l.length+1)*(128*(b+1))) := by
  induction l with
  | nil =>
    have hz : 0 < 2^b := Nat.pow_pos (by decide)
    have hm := joined (x := .pair .nil .nil) (v := 0) (a := 0) rfl rfl hz hz
    apply Run.tree stop (.nil (Nat.le_refl _)) hm
    simp only [List.length_nil,Meter.link]; omega
  | cons v l ih =>
    simp only [List.forall_mem_cons] at h
    have hf := Run.forest (ih h.2) (Run.nil (Nat.le_refl _)) (Nat.le_refl _)
    have hm := joined (x := .pair (array (v::l)) (.cons (.signed (magnitude l)) .nil))
      (v := v) (a := magnitude l) rfl rfl h.1 (smaller h.2)
    apply Run.tree (descend (.signed v) (array l)) hf hm
    rw [List.length_cons,Nat.succ_mul (l.length+1)]
    simp only [Meter.link]; omega

end MSSC.Header
