module

public import Convolution.Bounds

@[expose] public section
set_option autoImplicit false

/-! Allocation costs of building lists and path copying in a trie. -/

namespace MSSC
variable {x u v w d : Datum} {a b : Nat}

theorem Reach.trans (h : Reach x u) (g : Reach u v) : Reach x v := by
  induction g with
  | self => exact h
  | nil => exact .nil
  | zero => exact .zero
  | fst _ ih => exact ih.fst
  | snd _ ih => exact ih.snd
  | head _ _ ih ig => exact ih.head ig
  | tail _ ih => exact ih.tail
  | label _ _ ih ig => exact ih.label ig
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

theorem Reach.find (h : Reach x u) (hd : Reach x d) (s : List Bool) :
    Reach x (Datum.find d s u) := by
  induction s generalizing u with
  | nil => exact h.label hd
  | cons t _ ih => cases t
                   · exact ih h.left
                   · exact ih h.right

theorem Reach.member (h : Reach x u) (e : v ∈ u.items) : Reach x v := by
  induction u with
  | cons y l _ ih =>
    rw [Datum.items] at e
    rcases List.mem_cons.mp e with rfl|e
    · exact h.head .nil
    · exact ih h.tail e
  | _ => cases e

namespace Allocate

theorem path (h : Reach x u) (hd : Reach x d) (g : Allocate x v a) (s : List Bool) :
    Allocate x (Datum.put d v s u) (a+s.length+1) := by
  induction s generalizing u with
  | nil =>
    exact .node g (Allocate.reuse h.left) (Allocate.reuse h.right)
  | cons t s ih =>
    cases t
    · exact (Allocate.node (Allocate.reuse (h.label hd)) (ih h.left) (Allocate.reuse h.right)).pad (by simp; omega)
    · exact (Allocate.node (Allocate.reuse (h.label hd)) (Allocate.reuse h.left) (ih h.right)).pad (by simp; omega)

theorem zip (hu : Reach x u) (hv : Reach x v) :
    Allocate x (u.zip v) (2*u.items.length) := by
  induction u generalizing v with
  | cons y l _ ih =>
    cases v with
    | cons z r =>
      exact (Allocate.cons (.pair (Allocate.reuse (hu.head .nil)) (Allocate.reuse (hv.head .nil)))
        (ih hu.tail hv.tail)).pad (by simp [Datum.items]; omega)
    | _ => exact (Allocate.reuse .nil).pad (Nat.zero_le _)
  | _ => exact (Allocate.reuse .nil).pad (Nat.zero_le _)

theorem range (l : List Nat) (h : ∀ n ∈ l, n ≤ a) :
    Allocate x (.store (l.map Datum.num)) (l.length * (bits a + 2)) := by
  induction l with
  | nil => exact (Allocate.reuse .nil).pad (Nat.zero_le _)
  | cons n l ih =>
    apply (Allocate.cons (.num n) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht))) : Allocate x _ _).pad
    have hb := bits_mono (h n (by simp))
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem store (l : List Datum) (h : ∀ z ∈ l, Reach x z) :
    Allocate x (.store l) l.length := by
  induction l with
  | nil => exact .reuse .nil
  | cons y l ih =>
    exact (Allocate.cons (Allocate.reuse (h y (by simp))) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))).pad
      (by simp)

theorem flatten (u : Datum) :
    Allocate u (.store (u.items.flatMap Datum.items)) (mass u.items (fun v => v.items.length + 1)) := by
  apply (store _ (x := u) ?_).pad
  · induction u.items with
    | nil => exact Nat.le_refl _
    | cons v l ih => simp only [mass_cons,List.flatMap_cons,List.length_append]; omega
  · intro z h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    exact ((Reach.self (x := u)).member hv).member h

end Allocate
end MSSC
