module
public import Reach.ChaseCircle

@[expose] public section

/-! A local sheet consists of full stars. Departures of cut edges stay in the cyclic order but do not cross to the far endpoint. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Bool
abbrev Sheet := List Row
abbrev Lookup := Tree Row
def mate (w : Row) := w.2.1
def next (w : Row) := w.2.2.1
def src (w : Row) := w.2.2.2.1
def dst (w : Row) := w.2.2.2.2.1
def edge (w : Row) := w.2.2.2.2.2.1
def keep (w : Row) := w.2.2.2.2.2.2

def form (p : Ends Nat E) (r : Dart E → Dart E) (k : Signal E) (u : E → Nat)
    (j : Dart E → Nat) (x : Dart E) : Row :=
  (j x,j (twin x),j (spin r k x),site p x,site p (twin x),u x.1,k x.1)

def live (p : Ends Nat E) (a : Signal Nat) (x : Dart E) := a (site p x) = true
def slots (S : Sheet) := S.map Prod.fst
def pins (S : Sheet) := (S.filter (fun w => !keep w)).map Prod.fst
def directory (S : Sheet) := table (S.map fun w => (w.1,w))
def blank : Row := (0,0,0,0,0,0,false)
def get (D : Lookup) (n : Nat) := (D.get n).getD blank
def jump (D : Lookup) (n : Nat) := next (get D n)

structure Input (p : Ends Nat E) (r : Dart E → Dart E) (a : Signal Nat)
    (k : Signal E) (u : E → Nat) (j : Dart E → Nat) (S : Sheet) : Prop where
  edges : Inject u
  names : Inject j
  rows : ∀ w, w ∈ S ↔ ∃ x, live p a x ∧ form p r k u j x = w

variable {S : Sheet}
namespace Input
variable (h : Input p r a k u j S)
include h

theorem row (l : live p a x) : form p r k u j x ∈ S := (h.rows _).mpr ⟨x,l,rfl⟩

theorem read (m : live p a x) : get (directory S) (j x) = form p r k u j x := by
  have e : (directory S).get (j x) = some (form p r k u j x) := by
    apply table_unique
    intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨y,v,e⟩
      obtain ⟨z,_,rfl⟩ := (h.rows _).mp v
      obtain rfl := h.names (show j z = j x from (Prod.mk.inj e).1)
      exact (Prod.mk.inj e).2
    intro e
    subst w
    exact ⟨_,h.row m,rfl⟩
  rw [get,e,Option.getD_some]

theorem hop (m : live p a x) : jump (directory S) (j x) = j (spin r k x) := by rw [jump,h.read m]; rfl

theorem slot (n : Nat) : n ∈ slots S ↔ ∃ x, live p a x ∧ j x = n := by
  rw [slots,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨x,d,rfl⟩ := (h.rows _).mp m
    exact ⟨x,d,rfl⟩
  rintro ⟨_,m,rfl⟩
  exact ⟨_,h.row m,rfl⟩

theorem pin (n : Nat) : n ∈ pins S ↔ ∃ x, unglued p a k x ∧ j x = n := by
  rw [pins,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    obtain ⟨v,e⟩ := List.mem_filter.mp m
    obtain ⟨x,d,rfl⟩ := (h.rows _).mp v
    exact ⟨x,⟨d,by simpa [form,keep] using e⟩,rfl⟩
  rintro ⟨_,⟨m,e⟩,rfl⟩
  exact ⟨_,List.mem_filter.mpr ⟨h.row m,by simp [form,keep,e]⟩,rfl⟩

end Input

end Reach.Bay
