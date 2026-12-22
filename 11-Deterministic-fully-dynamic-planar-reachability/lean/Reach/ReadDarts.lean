module
public import Reach.ReadList

@[expose] public section

/-! Each record carries its own name, its opposite, the next dart at this vertex, and the two vertex names and edge name. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}

abbrev Row := Nat × Nat × Nat × Cotree.Item
abbrev Sheet := List Row
def out (a : Row) := a.2.2.2
def rotation (a : Row) := a.2.2.1
def mate (a : Row) := a.2.1
def form (p : Ends V E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (x : Dart E) : Row :=
  (j x,j (twin x),j (r x),v (site p x),v (site p (twin x)),u x.1)

structure Table (p : Ends V E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (S : Sheet) : Prop where
  edge : Inject u
  vertex : Inject v
  name : Inject j
  rows : ∀ a, a ∈ S ↔ ∃ x, form p r u v j x = a

def numbers (S : Sheet) := S.map Prod.fst
def turns (S : Sheet) : Wave.Arcs := S.map fun a => (mate a,rotation a)
def labels (S : Sheet) := RingCode.trace (turns S) (numbers S)
def dual (T : Tree Nat) (a : Row) : Cotree.Item :=
  (DF.owner T a.1,DF.owner T (mate a),(out a).2.2)
def graph (S : Sheet) : Cotree.Items := S.map (dual (labels S))
def faces (G : Cotree.Items) := uniques (G.map Prod.fst)
def mark (G : Cotree.Items) (R : Nat) :=
  Cotree.run G (faces G) ((faces G).headD 0) R
def flag (S : Sheet) (R : Nat) := mark (graph S) R

variable {S : Sheet}
namespace Table
variable (h : Table p r u v j S)
include h

theorem row (x) : form p r u v j x ∈ S := (h.rows _).mpr ⟨x,rfl⟩

theorem action : Acts (spin r ones) j (turns S) (numbers S) := by
  refine ⟨h.name,?_,?_⟩
  · intro i
    constructor
    · intro m
      obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,rfl⟩ := (h.rows _).mp k
      exact ⟨x,rfl⟩
    exact fun ⟨x,e⟩ => List.mem_map.mpr ⟨_,h.row x,e⟩
  intro i k
  constructor
  · intro m
    obtain ⟨a,l,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨x,rfl⟩ := (h.rows _).mp l
    exact ⟨twin x,rfl,by change j (r (twin (twin x))) = j (r x); rw [twin_twin]⟩
  rintro ⟨x,rfl,rfl⟩
  exact List.mem_map.mpr ⟨_,h.row (twin x),
    Prod.ext (congrArg j (twin_twin x)) rfl⟩

end Table

end Reach.Foil
