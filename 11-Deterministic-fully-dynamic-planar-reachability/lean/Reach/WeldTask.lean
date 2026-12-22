module
public import Reach.WeldCards

@[expose] public section

/-! Charged archive entry semantics. The input is constructed from resident summaries and the explicit cards surviving the direction filter. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

abbrev Entry := Bay.Clamp × Mesh
abbrev Task := Cards × List Entry

def shifted (e : Entry) := Sockets.adapt e.1 e.2
def input (f : Nat → Bool) (B : Task) :=
  Sockets.assemble (issued f B.1) (B.2.map shifted)
def merge (S : Bay.Sheet) (f : Nat → Bool) (B : Task) :=
  mesh (Bay.view S) (input f B)

def price (B : Task) := B.1.length + tally (fun t => Sweeps.length t.2) B.2
def width (S : Bay.Sheet) := total (Bay.view S)
structure Valid (S : Bay.Sheet) (f : Nat → Bool) (B : Task) (G : Net Nat)
    (T : PredV Nat) : Prop where
  usable : Bay.Usable S
  draw : Drawn (Bay.view S) T G
  signed : Cert G (graph (input f B)) T

variable {B : Task}

theorem Valid.holds (v : Valid S f B G T) : Holds G T (merge S f B) :=
  ⟨certified v.draw v.signed,ordinary v.draw v.signed⟩

theorem valid [DecidableEq E] [DecidableEq F]
    (s : Bay.Atlas p d r a (internal p a) L i u j S) (q : Even a)
    (d0 : Enabled j D f) (t : Partition a A)
    (c : CardsFor p j a A (Bay.volt p u S) B.1)
    {R : X → Entry} (m : ∀ w, w ∈ B.2 ↔ ∃ i, R i = w)
    (h : ∀ i, Holds (main p (A i) D (Bay.volt p u S)) (front p (A i)) (shifted (R i))) :
    Valid S f B (main p a D (Bay.volt p u S)) (front p a) := by
  have d : ∀ W, W ∈ B.2.map shifted ↔ ∃ i, shifted (R i) = W := by
    intro W
    rw [List.mem_map]
    exact ⟨fun ⟨x,u,l⟩ => by obtain ⟨i,rfl⟩ := (m _).mp u; exact ⟨i,l⟩,
      fun ⟨i,e⟩ => ⟨_,(m _).mpr ⟨i,rfl⟩,e⟩⟩
  exact ⟨s.usable,drawing s D,(supply t q (issue c d0) d h).restrict
    (fun x v => ⟨t.visible v,q x (front_in v)⟩)⟩

theorem updated [DecidableEq E] [DecidableEq F] {Z : X → Bay.Sheet}
    {R : X → Mesh} {o : X → F → F}
    (s : Bay.Atlas p d r a (internal p a) L i u j S) (q : Even a) (d0 : Enabled j D f)
    (t : Partition a A) (c : CardsFor p j a A (Bay.volt p u S) B.1)
    (m : ∀ w, w ∈ B.2 ↔ ∃ i, (Bay.clamp S (Z i),R i) = w)
    (z : ∀ i, Bay.Atlas p d r (A i) (internal p (A i)) L (o i) u j (Z i))
    (h : ∀ i, Done p u (A i) D (Z i) (R i)) :
    Valid S f B (main p a D (Bay.volt p u S)) (front p a) :=
  valid s q d0 t c m (fun i => adapted (z i) s (t.mono i) (h i))

end Reach.Weld
