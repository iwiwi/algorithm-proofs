module
public import Two.Storage

@[expose] public section
namespace Two.RAM

open Machine

/-- Price for a total of b operand digits and a positive word width.
At width one this is the full square, even for addition and comparisons. -/
def arithmetic (width b : Nat) := max b (b^2/width)

/-- Big-step costs. A branch executes only its chosen arm. The charge covers
the dispatcher, newly allocated records, and operands of arithmetic and
the counted trie operations. Unlisted calls have no execution. -/
inductive Executes {α : Type} [LE α] [DecidableLE α] (width : Nat) : Code → Datum α → Datum α → Nat → Prop where
  | copy : Executes width .copy a a 1
  | nil : Executes width .nil a .nil 1
  | lit : Executes width (.lit z) a (.num z) (bits z)
  | left : Executes width .left (.pair a b) a 1
  | right : Executes width .right (.pair a b) b 1
  | nullYes : Executes width .null .nil (.num 1) 1
  | nullNo : a ≠ .nil → Executes width .null a (.num 0) 1
  | order : Executes width .order (.pair (.sym x) (.sym y)) (.num (if x ≤ y then 1 else 0)) 1
  | math : Executes width (.math op) (.pair (.num x) (.num y)) (.num (op.act x y))
      (arithmetic width (bits x + bits y))
  | empty : Executes width .empty a (.dict .vacant) 1
  | get : Executes width .get (.pair (.dict d) (.num x)) (RAM.get d x).1 (RAM.get d x).2
  | set : Executes width .set (.pair (.dict d) (.pair (.num x) v)) (RAM.set d x v).1 (RAM.set d x v).2
  | seek : Executes width (.seek rev) (.pair (.dict d) (.pair (.num l) (.num r)))
      (RAM.seek rev d l r).1 (RAM.seek rev d l r).2
  | both : Executes width f a x i → Executes width g a y j → Executes width (.both f g) a (.pair x y) (i+j+1)
  | seq : Executes width f a x i → Executes width g x y j → Executes width (.seq f g) a y (i+j+1)
  | yes : Executes width t a (.num 1) i → Executes width f a x j → Executes width (.branch t f g) a x (i+j+1)
  | no : Executes width t a (.num 0) i → Executes width g a x j → Executes width (.branch t f g) a x (i+j+1)
  | stop : Executes width f a (.pair (.num 0) x) i → Executes width (.loop f) a x (i+1)
  | more : Executes width f a (.pair (.num 1) x) i → Executes width (.loop f) x y j →
      Executes width (.loop f) a y (i+j+1)

  | pathDone : Executes width t a (.num 0) i → Executes width f a z j →
      Executes width (.path t f c g) a z (i+j+1)
  | pathStep : Executes width t a (.num 1) i → Executes width c a b j → Executes width (.path t f c g) b x k →
      Executes width g (.pair a x) z l → Executes width (.path t f c g) a z (i+j+l+1+k)
  | forkDone : Executes width t a (.num 0) i → Executes width f a z j →
      Executes width (.fork t f c g) a z (i+j+1)
  | forkStep : Executes width t a (.num 1) i → Executes width c a (.pair b d) j →
      Executes width (.fork t f c g) b x k → Executes width (.fork t f c g) d y m →
      Executes width g (.pair a (.pair x y)) z l → Executes width (.fork t f c g) a z (i+j+l+1+k+m)

abbrev Run := @Executes Nat _ _

end Two.RAM
