module

public import Two.Problem

@[expose] public section

namespace Two.Machine

/-- Immutable machine values. A dictionary stores references at integer keys,
with nil denoting absence. Only an empty dictionary and single-key writes
create dictionaries. Every subvalue can be copied by reference. -/
inductive Cell where
  | nil
  | num (z : Int)
  /-- An opaque input symbol. Programs can only compare two symbols.
  There is no symbol literal or conversion to an integer. -/
  | sym (key : Nat)
  | pair (a b : Cell)
  | dict (entries : Int → Cell)

open Cell

/-- An upper estimate for signed binary length. -/
def bits (z : Int) : Nat := 2 + z.natAbs.log2

/-- Fixed arithmetic operations. Division and remainder are Euclidean. -/
inductive Op where
  | add | sub | mul | div | rem | le
  deriving DecidableEq

def Op.act : Op → Int → Int → Int
  | .add, a, b => a+b
  | .sub, a, b => a-b
  | .mul, a, b => a*b
  | .div, a, b => a/b
  | .rem, a, b => a%b
  | .le, a, b => if a ≤ b then 1 else 0

/-- A bounded inclusive search returns an extreme occupied key, or nil. -/
def Seek (d : Int → Cell) (rev : Bool) (l r : Int) (v : Cell) : Prop :=
  (v = nil ∧ ∀ i, l ≤ i → i ≤ r → d i = nil) ∨
  ∃ i, v = num i ∧ l ≤ i ∧ i ≤ r ∧ d i ≠ nil ∧
    ∀ j, l ≤ j → j ≤ r → d j ≠ nil → if rev then j ≤ i else i ≤ j

def put (d : Int → Cell) (k : Int) (v : Cell) : Int → Cell :=
  fun i => if i = k then v else d i

/-- First-order programs take one value and return one. Branch tests are
numerical. The body of a loop emits a continuation bit paired with its result. -/
inductive Code where
  | copy | nil | lit (z : Int)
  | left | right | null
  | order
  | math (op : Op)
  | empty | get | set | seek (rev : Bool)
  | both (f g : Code)
  | seq (f g : Code)
  | branch (test yes no : Code)
  | loop (body : Code)
  | path (test done child combine : Code)
  | fork (test done children combine : Code)

/-- Auxiliary costs at a reference width μ. A structural operation costs μ,
a digit pass costs μ per digit and arithmetic pays an additional square. A branch executes only its chosen arm. The charge covers
the dispatcher, newly allocated records, and operands of arithmetic and
binary-trie operations. Unlisted calls have no execution. -/
inductive Run (μ : Nat) : Code → Cell → Cell → Nat → Prop where
  | copy : Run μ .copy a a μ
  | nil : Run μ .nil a .nil μ
  | lit : Run μ (.lit z) a (.num z) (μ*bits z)
  | left : Run μ .left (.pair a b) a μ
  | right : Run μ .right (.pair a b) b μ
  | nullYes : Run μ .null .nil (.num 1) μ
  | nullNo : a ≠ .nil → Run μ .null a (.num 0) μ
  | order : Run μ .order (.pair (.sym x) (.sym y)) (.num (if x ≤ y then 1 else 0)) μ
  | math : Run μ (.math op) (.pair (.num x) (.num y)) (.num (op.act x y))
      (μ*(bits x + bits y)+(bits x + bits y)^2)
  | empty : Run μ .empty a (.dict (fun _ => .nil)) μ
  | get : Run μ .get (.pair (.dict d) (.num x)) (d x) (μ*bits x)
  | set : Run μ .set (.pair (.dict d) (.pair (.num x) v)) (.dict (put d x v)) (μ*bits x)
  | seek : Seek d rev l r v →
      Run μ (.seek rev) (.pair (.dict d) (.pair (.num l) (.num r))) v (μ*(bits l + bits r))
  | both : Run μ f a x i → Run μ g a y j → Run μ (.both f g) a (.pair x y) (i+j+μ)
  | seq : Run μ f a x i → Run μ g x y j → Run μ (.seq f g) a y (i+j+μ)
  | yes : Run μ t a (.num 1) i → Run μ f a x j → Run μ (.branch t f g) a x (i+j+μ)
  | no : Run μ t a (.num 0) i → Run μ g a x j → Run μ (.branch t f g) a x (i+j+μ)
  | stop : Run μ f a (.pair (.num 0) x) i → Run μ (.loop f) a x (i+μ)
  | more : Run μ f a (.pair (.num 1) x) i → Run μ (.loop f) x y j →
      Run μ (.loop f) a y (i+j+μ)

  | pathDone : Run μ t a (.num 0) i → Run μ f a z j →
      Run μ (.path t f c g) a z (i+j+μ)
  | pathStep : Run μ t a (.num 1) i → Run μ c a b j → Run μ (.path t f c g) b x k →
      Run μ g (.pair a x) z l → Run μ (.path t f c g) a z (i+j+l+μ+k)
  | forkDone : Run μ t a (.num 0) i → Run μ f a z j →
      Run μ (.fork t f c g) a z (i+j+μ)
  | forkStep : Run μ t a (.num 1) i → Run μ c a (.pair b d) j →
      Run μ (.fork t f c g) b x k → Run μ (.fork t f c g) d y m →
      Run μ g (.pair a (.pair x y)) z l → Run μ (.fork t f c g) a z (i+j+l+μ+k+m)

/-- The program actually runs, with the indicated upper bound. -/
def Within (μ : Nat) (p : Code) (a b : Cell) (c : Nat) : Prop :=
  ∃ t, Run μ p a b t ∧ t ≤ c

/-- Change the reference width when using a subroutine in another context. -/
theorem Run.reprice {u v m n t : Nat} {p : Code} {x y : Cell}
    (h : Run u p x y t) (cost : m ≤ n) (rise : m*v ≤ n*u) :
    ∃ t', Run v p x y t' ∧ m*t' ≤ n*t := by
  induction h with
  | copy => exact ⟨_,.copy,rise⟩
  | nil => exact ⟨_,.nil,rise⟩
  | lit => exact ⟨_,.lit,by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ rise⟩
  | left => exact ⟨_,.left,rise⟩
  | right => exact ⟨_,.right,rise⟩
  | nullYes => exact ⟨_,.nullYes,rise⟩
  | nullNo h => exact ⟨_,.nullNo h,rise⟩
  | order => exact ⟨_,.order,rise⟩
  | math => exact ⟨_,.math,by
      rw [Nat.mul_add,Nat.mul_add n,←Nat.mul_assoc,←Nat.mul_assoc n]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ rise) (Nat.mul_le_mul_right _ cost)⟩
  | empty => exact ⟨_,.empty,rise⟩
  | get => exact ⟨_,.get,by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ rise⟩
  | set => exact ⟨_,.set,by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ rise⟩
  | seek h => exact ⟨_,.seek h,by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ rise⟩
  | both _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.both ha hb,by simp only [Nat.mul_add]; omega⟩
  | seq _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.seq ha hb,by simp only [Nat.mul_add]; omega⟩
  | yes _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.yes ha hb,by simp only [Nat.mul_add]; omega⟩
  | no _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.no ha hb,by simp only [Nat.mul_add]; omega⟩
  | stop _ ha =>
    obtain ⟨_,ha,ha₁⟩ := ha
    exact ⟨_,.stop ha,by simp only [Nat.mul_add]; omega⟩
  | more _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.more ha hb,by simp only [Nat.mul_add]; omega⟩
  | pathDone _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.pathDone ha hb,by simp only [Nat.mul_add]; omega⟩
  | pathStep _ _ _ _ ha hb hc hd =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    obtain ⟨_,hc,hc₁⟩ := hc
    obtain ⟨_,hd,hd₁⟩ := hd
    exact ⟨_,.pathStep ha hb hc hd,by simp only [Nat.mul_add]; omega⟩
  | forkDone _ _ ha hb =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    exact ⟨_,.forkDone ha hb,by simp only [Nat.mul_add]; omega⟩
  | forkStep _ _ _ _ _ ha hb hc hd he =>
    obtain ⟨_,ha,ha₁⟩ := ha
    obtain ⟨_,hb,hb₁⟩ := hb
    obtain ⟨_,hc,hc₁⟩ := hc
    obtain ⟨_,hd,hd₁⟩ := hd
    obtain ⟨_,he,he₁⟩ := he
    exact ⟨_,.forkStep ha hb hc hd he,by simp only [Nat.mul_add]; omega⟩

end Two.Machine
