module

public import Interval.FormatBacked

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

/- Pointer-machine words. A reference carries the denotation of its
target in the semantics. Its payload is in the separate bank, host or
scratch allocation. Layout uses up to four physical words per field
for the tag, reference or literal, cached size and an auxiliary link. -/
inductive Field (τ : Domain) where
  | scalar (i : Nat)
  | endpoint (x : τ.T)
  | bank (h : Heap τ)
  | spatial (t : Tree τ)
  | slots (s : Slots τ)
  | jobs (xs : Jobs τ)
  | tokens (xs : Toks τ)
  | commands (xs : Commands τ)
  | plan (p : Plan τ)
  | path (owns : Bool) (p : Path)
  | handles (xs : List Nat)
  | initial (xs : List (Online.Span τ))

/-- A path in a borrowed field has backing elsewhere. All job,
token, command and plan roots have full buffer charges. -/
def backing : Field τ → Nat
  | .jobs xs => xs.length
  | .tokens xs => xs.length
  | .commands xs => xs.length
  | .plan p => planCells p
  | .path true p => p.length
  | .handles xs => xs.length
  | .initial xs => xs.length
  | _ => 0

def buffers (xs : List (Field τ)) := (xs.map backing).sum

theorem buffers_append (x y : List (Field τ)) :
    buffers (x++y) = buffers x + buffers y := by
  unfold buffers
  induction x with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

/-- A record has a lossless prefix encoding, a proven field bound,
and an exact count of its owned external buffer cells. -/
structure Codec (τ : Domain) (α : Type) where
  put : α → List (Field τ)
  size : Nat
  rent : α → Nat
  fits : ∀ x, (put x).length ≤ size
  exactRent : ∀ x, buffers (put x) = rent x
  cancel : ∀ x y u v, put x ++ u = put y ++ v → x = y ∧ u = v

variable {α β ι : Type}

theorem Codec.lossless (c : Codec τ α) (x y : α)
    (eq : c.put x = c.put y) : x = y :=
  (c.cancel x y [] [] (by rw [eq])).1

def atom (g : α → Field τ) (inj : ∀ x y, g x = g y → x = y) : Codec τ α where
  put x := [g x]
  size := 1
  rent x := backing (g x)
  fits _ := Nat.le_refl _
  exactRent _ := rfl
  cancel x y u v eq := by
    obtain ⟨a,b⟩ := List.cons.inj eq
    exact ⟨inj x y a,b⟩

def Codec.via (c : Codec τ β) (g : α → β) (inj : ∀ x y, g x = g y → x = y) :
    Codec τ α where
  put x := c.put (g x)
  size := c.size
  rent x := c.rent (g x)
  fits x := c.fits (g x)
  exactRent x := c.exactRent (g x)
  cancel x y u v eq :=
    (c.cancel (g x) (g y) u v eq).imp_left (inj x y)

def pair (a : Codec τ α) (b : Codec τ β) : Codec τ (α × β) where
  put x := a.put x.1 ++ b.put x.2
  size := a.size+b.size
  rent x := a.rent x.1 + b.rent x.2
  fits x := by rw [List.length_append]; exact Nat.add_le_add (a.fits _) (b.fits _)
  exactRent x := by rw [buffers_append,a.exactRent,b.exactRent]
  cancel x y u v eq := by
    rw [List.append_assoc,List.append_assoc] at eq
    obtain ⟨l,t⟩ := a.cancel _ _ _ _ eq
    obtain ⟨r,z⟩ := b.cancel _ _ _ _ t
    exact ⟨Prod.ext l r,z⟩

def either (a : Codec τ α) (b : Codec τ β) : Codec τ (Sum α β) where
  put
    | .inl x => .scalar 0 :: a.put x
    | .inr y => .scalar 1 :: b.put y
  size := max a.size b.size + 1
  rent
    | .inl x => a.rent x
    | .inr y => b.rent y
  fits x := by
    cases x with
    | inl v => exact Nat.succ_le_succ (Nat.le_trans (a.fits _) (Nat.le_max_left _ _))
    | inr v => exact Nat.succ_le_succ (Nat.le_trans (b.fits _) (Nat.le_max_right _ _))
  exactRent x := by
    cases x <;> simp only [buffers,List.map_cons,List.sum_cons,backing,Nat.zero_add]
    · exact a.exactRent _
    · exact b.exactRent _
  cancel x y u v eq := by
    cases x <;> cases y <;> simp only [List.cons_append,List.cons.injEq,Field.scalar.injEq] at eq
    · exact (a.cancel _ _ _ _ eq.2).imp_left (congrArg Sum.inl)
    · cases eq.1
    · cases eq.1
    · exact (b.cancel _ _ _ _ eq.2).imp_left (congrArg Sum.inr)

def tagged {V : ι → Type} (label : Codec τ ι) (col : ∀ i, Codec τ (V i))
    (n : Nat) (bound : ∀ i, (col i).size ≤ n) : Codec τ (Sigma V) where
  put x := label.put x.1 ++ (col x.1).put x.2
  size := label.size+n
  rent x := label.rent x.1 + (col x.1).rent x.2
  fits x := by
    rw [List.length_append]
    exact Nat.add_le_add (label.fits _) (Nat.le_trans ((col _).fits _) (bound _))
  exactRent x := by rw [buffers_append,label.exactRent,Codec.exactRent]
  cancel x y u v eq := by
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    rw [List.append_assoc,List.append_assoc] at eq
    obtain ⟨rfl,t⟩ := label.cancel i j _ _ eq
    exact ((col i).cancel x y _ _ t).imp_left (congrArg (Sigma.mk i))

end Format
end Engine
end Interval.Live
