module
public import Reach.PhaseRepair

@[expose] public section

/-! Conditions on a single old vertex before subdivision. Stable
names are required only for the incidences of its old edges. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

def route (u : E → J) : Rail E → Rail J := Sum.map (carry u) u

structure Aligned (p : Ends V E) (q : Ends Y J) (r : Dart E → Dart E) (s : Dart J → Dart J)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (j : Point V E → Nat) (k : Point Y J → Nat)
    (u : E → J) (v : V) (w : Y) (b : Bool) : Prop where
  centre : k (.inl w) = j (.inl v)
  head : ∀ x, site p x = v → site q (carry u x) = w
  name : ∀ x, site p x = v → ∀ a, k (.inr (u x.1,a)) = j (.inr (x.1,a))
  agrees : ∀ x, site p x = v → ∀ a, N (u x.1,a) = M (x.1,a)
  complete : ∀ y, site q y = w → ∃ x, site p x = v ∧ carry u x = y
  cyclic : b = false → ∀ x, site p x = v → s (carry u x) = carry u (r x)
  reflected : b = true → ∀ x, site p x = v → s (carry u (r x)) = carry u x

theorem arrow_eq {a : Ends Nat E} {c : Ends Nat J} {e : E} {f : J}
    (ends : c f = a e) (weights : ∀ z, N (f,z) = M (e,z)) :
    atEdge c N f = atEdge a M e := by
  funext a b
  simp [atEdge,site,twin,weights,ends]

theorem real_in {e : Rail E} : meets (ends p) e (.inl v) ↔
    ∃ x : Dart E, site p x = v ∧ e = .inl x := by
  cases e <;> simp [meets,ends,eq_comm]

theorem pin_in {e : Rail E} : meets (ends p) e (.inr x) ↔ e = .inl x ∨ e = .inr x.1 := by
  rcases x with ⟨f,b⟩
  cases b <;> cases e <;> simp [meets,ends,eq_comm]

namespace Aligned
variable (h : Aligned p q r s M N j k u v w b)
include h

theorem token (m : site p x = v) : k (.inr (carry u x)) = j (.inr x) := h.name _ m x.2

theorem spoke (m : site p x = v) :
    numberedEdges q k (route u (.inl x)) = numberedEdges p j (.inl x) ∧
    arrows q k N (route u (.inl x)) = arrows p j M (.inl x) := by
  have key : numberedEdges q k (route u (.inl x)) = numberedEdges p j (.inl x) := by
    change (k (.inl (site q (carry u x))),k (.inr (carry u x))) =
      (j (.inl (site p x)),j (.inr x))
    rw [m,h.head _ m,h.token m,h.centre]
  exact ⟨key,arrow_eq key (fun _ => rfl)⟩

theorem rail (m : site p x = v) :
    numberedEdges q k (route u (.inr x.1)) = numberedEdges p j (.inr x.1) ∧
    arrows q k N (route u (.inr x.1)) = arrows p j M (.inr x.1) := by
  have key : numberedEdges q k (route u (.inr x.1)) = numberedEdges p j (.inr x.1) :=
    Prod.ext (h.name _ m false) (h.name _ m true)
  exact ⟨key,arrow_eq key (h.agrees _ m)⟩

end Aligned
end Reach.Thirds
