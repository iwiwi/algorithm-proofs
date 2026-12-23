module

public import Two.Aligned
public import Two.Rank

@[expose] public section

namespace Two.Ordered

open RAM

variable {α : Type} [LE α] [DecidableLE α]

/-- The left machine uses ranks of the finite support. The right machine
uses the original symbols. Every symbol in either state comes from the
support. A dictionary carries a relation on its immediate contents. -/
inductive Rel (xs : List α) : Value → Datum α → Prop where
  | nil : Rel xs .nil .nil
  | num : Rel xs (.num n) (.num n)
  | sym {i x} (m : x ∈ xs) (e : i = rank xs x) : Rel xs (.sym i) (.sym x)
  | pair : Rel xs a x → Rel xs b y → Rel xs (.pair a b) (.pair x y)
  | dict {s t} (R : Value → Datum α → Prop) (h : Aligned R s t)
      (sub : ∀ a b, R a b → Rel xs a b) : Rel xs (.dict s) (.dict t)

namespace Rel

variable {xs : List α} {s : Trie Value} {t : Trie (Datum α)} {v : Value} {w : Datum α}

theorem store (h : Aligned (Rel xs) s t) : Rel xs (.dict s) (.dict t) :=
  .dict _ h fun _ _ r => r

theorem nonempty (h : Rel xs v w) (e : v ≠ .nil) : w ≠ .nil := by
  cases h <;> simp_all

theorem get (h : Aligned (Rel xs) s t) (i : Int) :
    Rel xs (RAM.get s i).1 (RAM.get t i).1 ∧ (RAM.get s i).2 = (RAM.get t i).2 := by
  refine ⟨?_,by simp [RAM.get]⟩
  have g := h.read (key i)
  simp only [RAM.get]
  generalize (Trie.read s (key i)).1 = a, (Trie.read t (key i)).1 = b at *
  cases g with
  | none => exact .nil
  | some r => exact r

theorem set (h : Aligned (Rel xs) s t) (i : Int) (e : Rel xs v w) :
    Rel xs (RAM.set s i v).1 (RAM.set t i w).1 ∧ (RAM.set s i v).2 = (RAM.set t i w).2 := by
  refine ⟨?_,by simp [RAM.set]⟩
  unfold RAM.set
  apply store
  apply h.write
  cases e with
  | nil => exact .none
  | num => exact .some .num
  | sym m k => exact .some (.sym m k)
  | pair a b => exact .some (.pair a b)
  | dict r u q => exact .some (.dict r u q)

theorem seek (h : Aligned (Rel xs) s t) (d : Bool) (l r : Int) :
    Rel xs (RAM.seek d s l r).1 (RAM.seek d t l r).1 ∧
      (RAM.seek d s l r).2 = (RAM.seek d t l r).2 := by
  have u := h.next d (key (if d then r else l))
  simp only [RAM.seek,Trie.next_cost]
  generalize (Trie.next d s (key (if d then r else l))).1 = a,
    (Trie.next d t (key (if d then r else l))).1 = b at *
  cases u with
  | none => exact ⟨.nil,rfl⟩
  | some g =>
    refine ⟨?_,rfl⟩
    cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
      split <;> first | exact .num | exact .nil

end Rel
end Two.Ordered
