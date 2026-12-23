module

public import Two.TapeRead

@[expose] public section

namespace Two

open Keys Machine

namespace Tape

/-- A superset of changed positions, which may include redundant writes. -/
def Edits (t u : Tape) (d : Keys) := ∀ z ∉ d,
  (z ∈ t.dom ↔ z ∈ u.dom) ∧ t.start z = u.start z

end Tape

namespace Machine

open Cell

variable {I : Type} {D : Context I} {P : I → Int} {t : I → Tape}
  {d : I → Keys} {m : I → Nat}

/-- The number of keys in one turn has short binary length. -/
theorem Keys_bound {P : Int} {s : Keys} (h : Inside P s) : (s.size : Int) ≤ P.toNat := by
  have e : s.list.Pairwise (fun x y => x.toNat < y.toNat) :=
    s.sorted.imp_of_mem (fun {x y} hx hy w => by
      have := h _ hx
      have := h _ hy
      omega)
  have t := ranks_bound Int.toNat e (lo:=0) (hi:=P.toNat)
    (fun x m => by have := h x m; omega)
  unfold size; omega

theorem Period.card {δ : Nat} (h : Period δ D P) (w : ∀ i, Inside (P i) (d i)) :
    Short D (fun i => (d i).size) :=
  h.read.small.mono (fun i => by have := h.pos i; have := Keys_bound (w i); omega)

end Machine
end Two
