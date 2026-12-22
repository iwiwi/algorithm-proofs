module
public import Reach.Changes

@[expose] public section

/-! A contiguous wedge taken from a cyclic order can be spliced
anywhere, either way up. Only its final outgoing corner is charged. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

variable {r s : Dart E → Dart E} {turn : Signal (Dart E)}
    {l k : List (Dart E)} {u v z : Dart E}

theorem succession (g : Line r u v (l++x::z::k)) : r x = z := by
  obtain ⟨_,_,h⟩ := g.breakAt
  cases h with
  | go a => cases a; rfl

theorem in_order (g : Line s u v (orderList t (l++x::z::k))) : neighbors s t x z := by
  cases t
  · exact succession g
  have eq : orderList true (l++x::z::k) = k.reverse++z::x::l.reverse := by
    simp [orderList,List.append_assoc]
  rw [eq] at g
  exact succession g

structure Wedge (r s : Dart E → Dart E) (turn : Signal (Dart E)) where
  body : List (Dart E)
  last : Dart E
  direction : Bool
  old : ∃ u v, Line r u v (body++[last])
  new : ∃ u v, Line s u v (orderList direction (body++[last]))
  same : ∀ x, x ∈ body++[last] → turn x = direction

def intactAt (r s : Dart E → Dart E) (turn : Signal (Dart E)) (x : Dart E) :=
  turn x = turn (r x) ∧ neighbors s (turn x) x (r x)

theorem Wedge.interior (w : Wedge r s turn) (m : x ∈ w.body) :
    intactAt r s turn x := by
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp m
  obtain ⟨z,l,q⟩ : ∃ z l, b++[w.last] = z::l := by
    cases b with
    | nil => exact ⟨_,_,rfl⟩
    | cons => exact ⟨_,_,rfl⟩
  have t : w.body++[w.last] = a++x::z::l := by
    rw [e,List.append_assoc,List.cons_append,q]
  obtain ⟨_,_,o⟩ := w.old
  obtain ⟨_,_,n⟩ := w.new
  have bit := w.same
  rw [t] at o n bit
  rw [intactAt,succession o,bit x (List.mem_append_right _ (.head _)),
    bit z (List.mem_append_right _ (.tail _ (.head _)))]
  exact ⟨rfl,in_order n⟩

def coversWedges (r s : Dart E → Dart E) (turn : Signal (Dart E))
    (W : List (Wedge r s turn)) :=
  ∀ x, intactAt r s turn x ∨ ∃ w, w ∈ W ∧ x ∈ w.body++[w.last]

theorem seam_budget {W : List (Wedge r s turn)} (c : coversWedges r s turn W) :
    Budget (fun x => ¬intactAt r s turn x) W.length := by
  refine ⟨W.map Wedge.last,by simp,?_⟩
  intro x m
  rcases c x with h|⟨w,e,l⟩
  · exact (m h).elim
  rcases List.mem_append.mp l with g|g
  · exact (m (w.interior g)).elim
  exact List.mem_map.mpr ⟨_,e,(List.mem_singleton.mp g).symm⟩

end Reach.Ports
