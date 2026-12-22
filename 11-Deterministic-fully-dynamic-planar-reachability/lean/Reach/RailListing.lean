module
public import Reach.RailPassage

@[expose] public section

/-! Enumeration of frontier keys, their outgoing rows, and the active connector list. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

variable {B : List Nat} {t : Foil.Row}

def slotsAt (S T a b h B k) := (front S T a b h B k).map fun i => (k,i)
def listAt (S T a b h B) := (List.range (h+1)).flatMap (slotsAt S T a b h B)
def crossings (S T a b h B) :=
  (listAt S T a b h B).flatMap fun z => fringe S T z.1 z.2
def crossingCard (t : Foil.Row) : Weld.Card :=
  (pair 2 t.1,tip t.1,tip (Foil.mate t),false)
def connectors (f : Flux.Signal Nat) (S T a b h B) :=
  Weld.issued f ((crossings S T a b h B).map crossingCard)
def fetched (D : Bank) (Z : Overlay) (S T a b h B) :=
  (listAt S T a b h B).map fun z => read D Z z.1 z.2
def exposedGraph (D : Bank) (Z : Overlay) (f : Flux.Signal Nat) (S T a b h B) :=
  Relay.network (connectors f S T a b h B) (fetched D Z S T a b h B)

theorem listed : (k,i) ∈ listAt S T a b h B ↔ k ≤ h ∧ i ∈ front S T a b h B k := by
  simp [listAt,slotsAt,Nat.lt_succ_iff]

theorem listing {z : Nat × Nat} :
    z ∈ listAt S T a b h B ↔ z.1 ≤ h ∧ z.2 ∈ front S T a b h B z.1 := listed

theorem crossings_at : t ∈ crossings S T a b h B ↔
    ∃ c : Seat S T a b h B, t ∈ fringe S T c.val.1 c.val.2 := by
  rw [crossings,List.mem_flatMap]
  exact ⟨fun ⟨z,m,e⟩ => ⟨⟨z,listing.mp m⟩,e⟩,fun ⟨c,u⟩ => ⟨_,listing.mpr c.property,u⟩⟩

theorem fetched_at (D Z S T a b h B e) :
    e ∈ fetched D Z S T a b h B ↔
      ∃ c : Seat S T a b h B, read D Z c.val.1 c.val.2 = e := by
  rw [fetched,List.mem_map]
  exact ⟨fun ⟨z,m,r⟩ => ⟨⟨z,listing.mp m⟩,r⟩,fun ⟨c,u⟩ => ⟨_,listing.mpr c.property,u⟩⟩

theorem connects {x y : Nat} :
    Brush.present (connectors f S T a b h B) x y ↔
      ∃ t ∈ crossings S T a b h B, f (pair 2 t.1) = true ∧ tip t.1 = x ∧
        tip (Foil.mate t) = y := by
  rw [Brush.present,Sparse.proj]
  simp only [connectors,Weld.issued,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨b,z,⟨⟨t,l,rfl⟩,e⟩,g⟩
    exact ⟨t,l,e,(Prod.mk.inj g).1,(Prod.mk.inj (Prod.mk.inj g).2).1⟩
  rintro ⟨t,l,e,u,v⟩
  exact ⟨false,_,⟨⟨_,l,rfl⟩,e⟩,Prod.ext u (Prod.ext v rfl)⟩

end
end Reach.Rails
