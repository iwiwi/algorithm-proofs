module

public import Two.Cost

@[expose] public section

namespace Two.Machine

open Cell

theorem twoBound (n : Nat) : n + 1 ≤ 2 ^ (n.log2 + 1) := by
  by_cases e : n = 0
  · subst n; decide
  · exact (Nat.log2_lt e).mp (Nat.lt_succ_self _)

theorem logUpper {n k : Nat} (hk : n < 2^k) (pos : 0 < k) : n.log2 < k := by
  by_cases e : n = 0
  · simp [e,pos]
  exact (Nat.log2_lt e).mpr hk

theorem bits_mono {a b : Int} (ha : a.natAbs ≤ b.natAbs) : bits a ≤ bits b := by
  have q := logUpper (n:=a.natAbs) (k:=b.natAbs.log2 + 1)
    (Nat.le_trans (Nat.succ_le_succ ha) (twoBound _)) (by omega)
  unfold bits
  omega

theorem bits_math (op : Op) (a b : Int) : bits (op.act a b) ≤ bits a + bits b := by
  by_cases eq : op = .le
  · subst op
    rw [Op.act]
    have h : 2 ≤ bits a := by unfold bits; omega
    split <;> change 2 ≤ _ <;> omega
  have c : (op.act a b).natAbs + 1 ≤ (a.natAbs+1)*(b.natAbs+1) := by
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    cases op <;> rw [Op.act]
    · have := Int.natAbs_add_le a b
      omega
    · have := Int.natAbs_sub_le a b
      omega
    · rw [Int.natAbs_mul]
      omega
    · have := Int.natAbs_ediv_le_natAbs a b
      omega
    · by_cases e : b = 0
      · rw [e, Int.emod_zero]
        omega
      have := Int.emod_nonneg a e
      have := Int.emod_lt a e
      omega
    · contradiction
  have d := Nat.le_trans c (Nat.mul_le_mul (twoBound _) (twoBound _))
  rw [← Nat.pow_add] at d
  have := logUpper d (by omega)
  unfold bits
  omega

variable {δ : Nat} {I J : Type} {D : Context I} {x y : I → Int}

theorem Short.mono (h : Short D y) (u : ∀ i, (x i).natAbs ≤ (y i).natAbs) :
    Short D x := Poly.mono h (fun i => bits_mono (u i))

theorem Short.int (D : Context I) (n : Int) : Short D (fun _ => n) :=
  Poly.const D (bits n)

theorem Short.op (ha : Short D x) (hb : Short D y) (o : Op) :
    Short D (fun i => o.act (x i) (y i)) :=
  Poly.mono (Poly.add ha hb) (fun _ => bits_math ..)

theorem Short.add (ha : Short D x) (hb : Short D y) : Short D (fun i => x i + y i) :=
  ha.op hb .add

theorem Short.sub (ha : Short D x) (hb : Short D y) : Short D (fun i => x i - y i) :=
  ha.op hb .sub

theorem Short.mul (ha : Short D x) (hb : Short D y) : Short D (fun i => x i * y i) :=
  ha.op hb .mul

theorem Short.pull (h : Short D x) (g : J → I) : Short (D.pull g) (fun j => x (g j)) :=
  Poly.pull h g

def Word.pull (h : Word δ D x) (g : J → I) : Word δ (D.pull g) (fun j => x (g j)) :=
  ⟨h.read.pull g,h.small.pull g⟩

def Word.plus (h : Word δ D x) (b : I → Cell) : Word δ (D.plus b) x :=
  ⟨h.read.plus b,h.small⟩

def Word.raiseTo (a : Word δ D x) (j : Nat) (le : δ ≤ j := by decide) : Word j D x :=
  ⟨a.read.raiseTo j le,a.small⟩

def Word.int (D : Context I) (n : Int) : Word δ D (fun _ => n) :=
  ⟨(Fast.input D).unary (.lit n) ((Poly.size D).mul (Poly.const D (bits n))) (fun _ => .lit),Short.int D n⟩

def Word.act (a : Word δ D x) (b : Word δ D y) (op : Op) :
    Word δ D (fun i => op.act (x i) (y i)) :=
  ⟨(a.read.both b.read).unary (.math op)
    (((Poly.size D).mul (Poly.add a.small b.small)).add ((Poly.add a.small b.small).pow 2))
    (fun _ => .math),a.small.op b.small op⟩

def Word.add (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => x i + y i) :=
  a.act b .add

def Word.sub (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => x i - y i) :=
  a.act b .sub

def Word.mul (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => x i * y i) :=
  a.act b .mul

def Word.div (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => x i / y i) :=
  a.act b .div

def Word.mod (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => x i % y i) :=
  a.act b .rem

def Word.eq (a : Word δ D x) (e : ∀ i, x i = y i) : Word δ D y := by
  rw [← funext e]
  exact a

def Fast.get {d : I → Int → Cell} (h : Fast δ D (fun i => dict (d i)))
    (a : Word δ D x) : Fast δ D (fun i => d i (x i)) :=
  (h.both a.read).unary .get ((Poly.size D).mul a.small) (fun _ => .get)

def Fast.set {d : I → Int → Cell} {v : I → Cell} (h : Fast δ D (fun i => dict (d i)))
    (a : Word δ D x) (b : Fast δ D v) :
    Fast δ D (fun i => dict (put (d i) (x i) (v i))) :=
  (h.both (a.read.both b)).unary .set ((Poly.size D).mul a.small) (fun _ => .set)

def Fast.seek {d : I → Int → Cell} {v : I → Cell}
    (h : Fast δ D (fun i => dict (d i))) (a : Word δ D x) (b : Word δ D y)
    (rev : Bool) (e : ∀ i, Seek (d i) rev (x i) (y i) (v i)) :
    Fast δ D v :=
  (h.both (a.read.both b.read)).unary (.seek rev) ((Poly.size D).mul (Poly.add a.small b.small))
    (fun i => .seek (e i))

end Two.Machine
