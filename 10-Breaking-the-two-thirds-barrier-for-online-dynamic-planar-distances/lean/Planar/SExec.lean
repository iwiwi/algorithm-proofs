module
public import Planar.SCell

@[expose] public section

/- Uniform finite syntax. The only recursion is a tree traversal.
   'enter' returns a frame and zero, one, or two recursive arguments.
   'leave' receives that frame and the ordered list of answers. A
   one-child recursion also suffices for an unbounded while loop.
   Evaluation uses immutable references. Each constructor and each
   call frame costs at least one unit. Stack and allocation are bounded
   by total work even if there is no reclamation during a call. -/
namespace Planar.SCPU
open Cell

inductive Run : Cmd → Cell → Cell → Nat → Prop where
  | op (p : Op) (x : Cell) : Run (.op p) x (p.out x) (p.price x)
  | seq {p q x y z m n} (a : Run p x y m) (b : Run q y z n) :
      Run (.seq p q) x z (m+n+1)
  | both {p q x y z m n} (a : Run p x y m) (b : Run q x z n) :
      Run (.both p q) x (.pair y z) (m+n+1)
  | yes {t p q x y z m n} (a : Run t x z m) (g : z.nilp = false) (b : Run p x y n) :
      Run (.test t p q) x y (m+n+1)
  | no {t p q x y z m n} (a : Run t x z m) (g : z.nilp = true) (b : Run q x y n) :
      Run (.test t p q) x y (m+n+1)
  | leaf {p q x y s m n} (a : Run p x (.pair s .nil) m) (b : Run q (.pair s .nil) y n) :
      Run (.walk p q) x y (m+n+6)
  | one {p q x y s u v m t n}
      (a : Run p x (.pair s (.pair u .nil)) m)
      (b : Run (.walk p q) u v t)
      (c : Run q (.pair s (.pair v .nil)) y n) :
      Run (.walk p q) x y (m+n+t+6)
  | two {p q x y s u v h j m t k n}
      (a : Run p x (.pair s (.pair u (.pair h .nil))) m)
      (b : Run (.walk p q) u v t)
      (c : Run (.walk p q) h j k)
      (d : Run q (.pair s (.pair v (.pair j .nil))) y n) :
      Run (.walk p q) x y (m+n+t+k+6)

variable {p q : Cmd} {x y z : Cell} {m n : Nat}

theorem Run.positive (h : Run p x y m) : 0 < m := by
  cases h with
  | op => exact Op.positive ..
  | _ => omega

theorem Run.unique (h : Run p x y m) (g : Run p x z n) : y = z ∧ m = n := by
  induction h generalizing z n with
  | op => cases g; exact ⟨rfl,rfl⟩
  | seq _ _ a b =>
    cases g with
    | seq c d =>
      obtain ⟨rfl,rfl⟩ := a c
      obtain ⟨rfl,rfl⟩ := b d
      exact ⟨rfl,rfl⟩
  | both _ _ a b =>
    cases g with
    | both c d =>
      obtain ⟨rfl,rfl⟩ := a c
      obtain ⟨rfl,rfl⟩ := b d
      exact ⟨rfl,rfl⟩
  | yes _ i _ a b =>
    cases g with
    | yes c _ d =>
      obtain ⟨_,rfl⟩ := a c
      obtain ⟨rfl,rfl⟩ := b d
      exact ⟨rfl,rfl⟩
    | no c j _ => obtain ⟨rfl,_⟩ := a c; rw [i] at j; contradiction
  | no _ i _ a b =>
    cases g with
    | no c _ d =>
      obtain ⟨_,rfl⟩ := a c
      obtain ⟨rfl,rfl⟩ := b d
      exact ⟨rfl,rfl⟩
    | yes c j _ => obtain ⟨rfl,_⟩ := a c; rw [i] at j; contradiction
  | leaf _ _ a b =>
    cases g with
    | leaf c d =>
      obtain ⟨e,rfl⟩ := a c
      cases e
      obtain ⟨rfl,rfl⟩ := b d
      exact ⟨rfl,rfl⟩
    | one c _ _ | two c _ _ _ => cases (a c).1
  | one _ _ _ a b c =>
    cases g with
    | one u v w =>
      obtain ⟨e,rfl⟩ := a u
      cases e
      obtain ⟨rfl,rfl⟩ := b v
      obtain ⟨rfl,rfl⟩ := c w
      exact ⟨rfl,rfl⟩
    | leaf d _ | two d _ _ _ => cases (a d).1
  | two _ _ _ _ a b c d =>
    cases g with
    | two u v w s =>
      obtain ⟨e,rfl⟩ := a u
      cases e
      obtain ⟨rfl,rfl⟩ := b v
      obtain ⟨rfl,rfl⟩ := c w
      obtain ⟨rfl,rfl⟩ := d s
      exact ⟨rfl,rfl⟩
    | leaf u _ | one u _ _ => cases (a u).1

end Planar.SCPU
