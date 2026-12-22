module
public import Reach.KeyBits

@[expose] public section

/-! The persistent sparse dictionary and the encoding of each node. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}

inductive Tree (X : Type) where
  | tip
  | node (val : Option X) (lo hi : Tree X)

namespace Tree

def value : Tree X → Option X
  | .tip => none
  | .node v _ _ => v

def atBit (t : Tree X) (b : Bool) : Tree X :=
  match t with
  | .tip => .tip
  | .node _ l r => if b then r else l

def kids (t : Tree X) := (t.atBit false,t.atBit true)

def sub (t : Tree X) (l : List Bool) := l.foldl atBit t

def getAt (t : Tree X) (l : List Bool) := (t.sub l).value

def get (t : Tree X) (n : Nat) := t.getAt (digits n)

theorem sub_cons (t : Tree X) (b : Bool) (l : List Bool) :
    t.sub (b::l) = (t.atBit b).sub l := rfl

theorem sub_snoc (t : Tree X) (b : Bool) (l : List Bool) :
    t.sub (l++[b]) = (t.sub l).atBit b := by rw [sub,List.foldl_append]; rfl

theorem sub_tip (l : List Bool) : (tip : Tree X).sub l = tip := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem tip_get (n : Nat) : (tip : Tree X).get n = none := by
  rw [get,getAt,sub_tip]; rfl

def pack [Store X] : Tree X → Data
  | .tip => put ((none : Option X),(none : Option (Data × Data)))
  | .node v l r => put (v,some (pack l,pack r))

instance [Store X] : Store (Tree X) := ⟨pack⟩

def optKids : Tree X → Option (Tree X × Tree X)
  | .tip => none
  | .node _ l r => some (l,r)

theorem put_fields [Store X] (t : Tree X) : put t = put (t.value,t.optKids) := by
  cases t <;> rfl

theorem kid_cases (t : Tree X) : t.kids = t.optKids.getD (.tip,.tip) := by
  cases t <;> rfl

variable [Store X] {t v : Tree X} {B : Nat} {b : Bool}

theorem valid_tip (h : 1 < B) : valid B (put (tip : Tree X)) := by
  have q : 0 < B := by omega
  exact ⟨⟨q,q⟩,⟨q,q⟩⟩

theorem valid_node {u : Option X} (h : 1 < B) :
    valid B (put (node u t v)) ↔ valid B (put u) ∧ valid B (put t) ∧ valid B (put v) := by
  change (_ ∧ 1 < B ∧ _ ∧ _) ↔ _
  simp only [h,true_and]; rfl

theorem valid_val (h : valid B (put t)) : valid B (put t.value) := by
  rw [put_fields] at h; exact h.1

theorem valid_bit (h : valid B (put t)) (b : Bool) : valid B (put (t.atBit b)) := by
  cases t with
  | tip => exact h
  | node u l r =>
    cases b
    · exact h.2.2.1
    · exact h.2.2.2

theorem valid_sub (h : valid B (put t)) (l : List Bool) : valid B (put (t.sub l)) := by
  induction l generalizing t with
  | nil => exact h
  | cons b l ih => exact ih (valid_bit h b)

end Tree

end Reach.Alg
