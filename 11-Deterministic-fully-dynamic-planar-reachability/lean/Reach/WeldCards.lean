module
public import Reach.WeldSupply

@[expose] public section

/-! Explicit parent strips. Both directions have their own key, so deleting a single arc leaves its reverse unaffected. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

abbrev Card := Nat × Arc
abbrev Cards := List Card

def card (P : Bay.Sheet) (t : Bay.Row) : Card :=
  (t.1,Bay.src t,Bay.dst t,Bay.sample P t)
def mark (p : Ends Nat E) (j : Dart E → Nat) (z : Signal E) (x : Dart E) : Card :=
  (j x,site p x,site p (twin x),z x.1)
def CardsFor (p : Ends Nat E) (j : Dart E → Nat) (a : Signal Nat)
    (A : X → Signal Nat) (z : Signal E) (C : Cards) :=
  ∀ t, t ∈ C ↔ ∃ x, saved p a A x.1 ∧ mark p j z x = t
def issued (f : Nat → Bool) (C : Cards) : List Arc := (C.filter (fun t => f t.1)).map Prod.snd

def Enabled (j : Dart E → Nat) (D : PredV (Dart E)) (f : Nat → Bool) :=
  ∀ x, f (j x) = true ↔ D x

theorem mark_form (P : Bay.Sheet) (x : Dart E) :
    card P (Bay.form p r k u j x) = mark p j (Bay.volt p u P) x := by
  rw [card,Bay.form_sample]; rfl

theorem make_cards {R : Bay.Sheet}
    (S : Bay.Sheet)
    (t : ∀ y, y ∈ R ↔ ∃ x, saved p a A x.1 ∧ Bay.form p r (internal p a) u j x = y) :
    CardsFor p j a A (Bay.volt p u S) (R.map (card S)) := by
  intro c
  rw [List.mem_map]
  constructor
  · rintro ⟨y,l,rfl⟩
    obtain ⟨x,m,rfl⟩ := (t _).mp l
    exact ⟨x,m,(mark_form ..).symm⟩
  rintro ⟨x,m,rfl⟩
  exact ⟨_,(t _).mpr ⟨x,m,rfl⟩,mark_form ..⟩

theorem issue {C : Cards} (t : CardsFor p j a A z C) (q : Enabled j D f) :
    graph (issued f C) = links p a A D z := by
  funext x y; apply propext
  rw [graph,issued,List.mem_map]
  constructor
  · rintro ⟨c,r,h⟩
    obtain ⟨m,n⟩ := List.mem_filter.mp r
    obtain ⟨b,u,rfl⟩ := (t c).mp m
    obtain ⟨l,v,w⟩ := show site p b = x.1 ∧ site p (twin b) = y.1 ∧
        z b.1 = (x.2 ^^ y.2) from by simpa only [mark,Prod.mk.injEq] using h
    exact ⟨b,u.1,⟨u,(q b).mp n⟩,l,v,w.symm⟩
  rintro ⟨b,_,⟨m,n⟩,r,s,w⟩
  exact ⟨_,List.mem_filter.mpr ⟨(t _).mpr ⟨b,m,rfl⟩,(q b).mpr n⟩,
    Prod.ext r (Prod.ext s w.symm)⟩

end Reach.Weld
