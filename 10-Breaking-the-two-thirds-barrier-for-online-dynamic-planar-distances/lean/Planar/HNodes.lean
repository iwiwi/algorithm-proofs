module
public import Planar.SConclusion

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit

def tag : Cell → Tag
  | .nil => .free
  | .pair .. => .link
  | .atom z => if z = 0 then .zero else digit z

def lhs : Cell → Cell
  | .nil => nil
  | .pair x _ => x
  | .atom z => if z = 0 then nil else atom (up z)

def rhs : Cell → Cell
  | .pair _ y => y
  | _ => nil

def material (m : Cell → Nat) (x : Cell) : Frame := ⟨tag x,m (lhs x),m (rhs x)⟩
def rank : Cell → Nat
  | .nil => 0
  | .atom z => z.natAbs+1
  | .pair x y => rank x+rank y+1

theorem left_lt {x : Cell} (h : x ≠ nil) : rank (lhs x) < rank x := by
  cases x with
  | nil => contradiction
  | pair => simp [lhs,rank];omega
  | atom z =>
    simp only [lhs];split
    · simp [rank]
    · rename_i l;exact Nat.succ_lt_succ (up_lt l)

theorem right_lt {x : Cell} (h : x ≠ nil) : rank (rhs x) < rank x := by
  cases x with
  | nil => contradiction
  | atom | pair => simp [rhs,rank] <;> omega

theorem restore (z : Int) :
    consBit (decide (z < 0)) (decide (z.natAbs % 2 = 1)) (up z) = z := by
  simp only [consBit,decide_eq_true_eq,up]
  split <;> split <;> omega

def decode (a : Tag) (x y : Cell) : Cell :=
  match a with
  | .free => nil
  | .link => pair x y
  | .zero => atom 0
  | .digit n o => atom (consBit n o x.value)

theorem structural (x : Cell) : decode (tag x) (lhs x) (rhs x) = x := by
  cases x with
  | nil | pair => rfl
  | atom z =>
    by_cases h : z = 0
    · simp [tag,h,decode]
    simp only [tag,lhs,ite_eq_right h,digit,decode,val,restore]

theorem occupied {x : Cell} (h : x ≠ nil) : tag x ≠ .free := by
  intro q;apply h;rw [←structural x,q];rfl

def Known (L : List Cell) (x : Cell) := x = nil ∨ x ∈ L
def Closed (L : List Cell) := ∀ x ∈ L, Known L (lhs x) ∧ Known L (rhs x)
def edges (L : List Cell) (x : Cell) := Known L (lhs x) ∧ Known L (rhs x)

variable {x y : Cell} {L M : List Cell} {m : Cell → Nat}

theorem Known.none (L) : Known L nil := .inl rfl
theorem Known.expand (h : Known L x) (a : L ⊆ M) : Known M x := h.imp_right (fun v => a v)
theorem Known.edges (h : Known L x) (a : Closed L) : edges L x := by
  rcases h with rfl|h
  · exact ⟨.inl rfl,.inl rfl⟩
  exact a _ h

def Separates (L : List Cell) (m : Cell → Nat) :=
  ∀ x y, Known L x → Known L y → m x = m y → x = y

theorem Separates.node (u : Separates L m) (p : edges L x) (q : edges L y)
    (h : material m x = material m y) : x = y := by
  have e := Frame.mk.inj h
  have a := u _ _ p.1 q.1 e.2.1
  have b := u _ _ p.2 q.2 e.2.2
  exact (structural x).symm.trans (by rw [e.1,a,b,structural])

end Planar.SCPU.Heap
