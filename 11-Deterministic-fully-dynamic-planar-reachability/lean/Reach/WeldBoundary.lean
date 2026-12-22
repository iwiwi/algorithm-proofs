module
public import Reach.WeldJoin

@[expose] public section

/-! Exposed vertices in a union and the exact complement of all child interiors. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

def openSet (a : Signal Nat) : PredV Nat := fun x => a x = true
def exposed (p : Ends Nat E) (A : X → Signal Nat) : PredV Nat :=
  fun x => ∀ i, A i x = true → front p (A i) x
def saved (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat) : PredV E :=
  fun e => internal p a e = true ∧ ∀ i, internal p (A i) e = false

def spare (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat)
    (D : PredV (Dart E)) := fun x : Dart E => saved p a A x.1 ∧ D x
def links (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat)
    (D : PredV (Dart E)) (z : Signal E) := main p a (spare p a A D) z

theorem front_in {v} (m : front p a v) : a v = true := by
  obtain ⟨x,t,rfl⟩ := Bay.term.mp m; exact t.1

theorem supported (p : Ends Nat E) (a D z) : Near (main p a D z) (openSet a) := by
  rintro x y ⟨t,h,_,r,s,_⟩
  rw [← r,← s]
  exact ⟨induced_ends p a t h,induced_ends p a (twin t) h⟩

theorem net_supported (h : Holds G (front p a) W) :
    Near (net W) (openSet a) :=
  fun _ _ e => ⟨front_in (h.tips e).1,front_in (h.tips e).2⟩

structure Partition (a : Signal Nat) (A : X → Signal Nat) : Prop where
  mono : ∀ i x, A i x = true → a x = true
  apart : ∀ i j x, A i x = true → A j x = true → i = j

theorem Partition.visible (t : Partition a A) {v} (e : front p a v) : exposed p A v := by
  obtain ⟨x,h,rfl⟩ := Bay.term.mp e
  intro i l
  refine Bay.term.mpr ⟨x,⟨l,?_⟩,rfl⟩
  cases m : internal p (A i) x.1
  · rfl
  exact Bool.noConfusion (h.2.symm.trans (inside (t.mono i) m))

theorem meet_links (p : Ends Nat E) (a : Signal Nat) (A : X → Signal Nat) (D z) :
    Near (links p a A D z) (exposed p A) := by
  rintro x y ⟨t,_,⟨⟨_,h⟩,_⟩,r,s,_⟩
  rw [←r,←s]
  exact ⟨fun i u => Bay.term.mpr ⟨t,⟨u,h i⟩,rfl⟩,
    fun i u => Bay.term.mpr ⟨twin t,⟨u,h i⟩,rfl⟩⟩

theorem Partition.decompose (t : Partition a A) (p : Ends Nat E) (D z) :
    join (bundle (links p a A D z) (fun i => main p (A i) D z)) = main p a D z := by
  funext x y; apply propext
  constructor
  · rintro ⟨_|i,⟨w,m,q,r,s,h⟩⟩
    · exact ⟨w,m,q.2,r,s,h⟩
    exact ⟨w,inside (t.mono i) m,q,r,s,h⟩
  rintro ⟨w,m,q,r,s,h⟩
  by_cases e : ∃ i, internal p (A i) w.1 = true
  · obtain ⟨i,u⟩ := e; exact ⟨some i,w,u,q,r,s,h⟩
  exact ⟨none,w,m,⟨⟨m,fun i => by simpa using (show ¬ internal p (A i) w.1 = true from fun u => e ⟨i,u⟩)⟩,q⟩,r,s,h⟩

end Reach.Weld
