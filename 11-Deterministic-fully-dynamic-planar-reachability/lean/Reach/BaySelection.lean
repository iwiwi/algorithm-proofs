module
public import Reach.BayCuts

@[expose] public section

/-! Choice of names aligned with the two traced cycles, including the empty case. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

abbrev Pin (p : Ends Nat E) (a : Signal Nat) (k : Signal E) :=
  {x // unglued p a k x}

def embed (p : Ends Nat E) (a : Signal Nat) (k : Signal E) (x : Pin p a k) := x.val
abbrev label (p : Ends Nat E) (a : Signal Nat) (k : Signal E) (d : Ends F E) (i : F → F) :=
  anchor (relabel d i) (embed p a k)

omit [DecidableEq E] [DecidableEq F] in
theorem gates (p : Ends Nat E) (a k) : Gates p a k (embed p a k) :=
  ⟨fun h => Subtype.ext h,fun x =>
    ⟨fun ⟨y,e⟩ => e ▸ y.property,fun v => ⟨⟨x,v⟩,rfl⟩⟩⟩

structure Aligned {X : Type} (S : Sheet) (u : X → Dart E) (j : Dart E → Nat)
    (g : X → F) (f : Bool → F) (two : Bool) : Prop where
  hit : ∀ b, (b = false ∨ two = true) →
    ((¬imageOf g (f b)) ∧ take (rings S) b = []) ∨
      ∃ x, g x = f b ∧ take (rings S) b = orbit (directory S) (j (u x))
  one : two = false → take (rings S) true = []

namespace Atlas
variable (h : Atlas p d r a k L i u j S)
include h

omit [DecidableEq E] in
theorem unique : Inject (anchor p (embed p a k)) :=
  fun {x y} m => Subtype.ext (h.diff _ _ x.property y.property m)

theorem select :
    ∃ f two v, Names (label p a k d i) f two v ∧
      Aligned S (embed p a k) j (label p a k d i) f two := by
  obtain ⟨w,z⟩ := h.faces
  rcases h.cases with ⟨no,g⟩|⟨x,m,e,g⟩|⟨x,y,m,n,t,g⟩
  · obtain ⟨q,_⟩ := z.root
    refine ⟨fun _ => q,false,w,⟨fun x => (no _ x.property).elim,fun _ => rfl,by simp,by simp,
      by simp,fun _ => z⟩,?_,?_⟩
    · exact fun b _ => .inl ⟨fun ⟨x,_⟩ => no _ x.property,by cases b <;> rw [g] <;> rfl⟩
    exact fun _ => by rw [g]; rfl
  · refine ⟨fun _ => tag d i x,false,w,⟨fun y => .inl (e _ y.property),fun _ => rfl,
      by simp,by simp,by simp,fun _ => z⟩,?_,?_⟩
    · rintro _ (rfl|bad)
      · exact .inr ⟨⟨x,m⟩,rfl,by rw [g]; rfl⟩
      contradiction
    exact fun _ => by rw [g]; rfl
  obtain ⟨v,b,c⟩ := take_two z t
  obtain ⟨r,s,l⟩ := h.thin
  have q : tag d i x ∈ r := l _ ⟨x,m,rfl⟩
  have u : tag d i y ∈ r := l _ ⟨y,n,rfl⟩
  let f : Bool → F := fun b => if b then tag d i y else tag d i x
  refine ⟨f,true,v,⟨fun w => three s q u (l _ ⟨_,w.property,rfl⟩) t,by simp,?_,fun _ => t,?_,
    by simp⟩,?_,by simp⟩
  · intro _ a
    cases a
    · exact ⟨⟨x,m⟩,rfl⟩
    exact ⟨⟨y,n⟩,rfl⟩
  · intro _ a; cases a; exact c; exact b
  intro a _
  rw [g]
  cases a
  · exact .inr ⟨⟨x,m⟩,rfl,rfl⟩
  exact .inr ⟨⟨y,n⟩,rfl,rfl⟩

end Atlas

end Reach.Bay
