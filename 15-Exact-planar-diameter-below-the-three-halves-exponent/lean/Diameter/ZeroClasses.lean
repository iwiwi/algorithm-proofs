module

public import Diameter.ZeroLinks

@[expose] public section

/-!
# The terminal quotient

Representatives serve only to state distances on equivalence classes.
The search consumes only the densely stored map from old to new indices.
-/

namespace Diameter.Tiny

open Planar.QCircuit

variable {V : Type} {G : Graph V} {xs : List (Data V)} {b : Labels V} {k : Nat}
  {z t R : Nat} (a : World G xs) (p : Ranked xs b) (pos : ∀ x y c, G x y c → 0 ≤ c)

def Ranked.id (p : Ranked xs b) (x : V) (h : terminal xs x) : Fin b.n :=
  ⟨b.no x,p.range x h⟩

theorem lookup (x) (m : terminal xs x) :
    (component b xs).out.2 x = (zeroLabel b xs).out.2 (p.id x m) :=
  dite_eq_left (p.range x m)

theorem spec_zero (cap : b.n ≤ 2^k) :
    Strong.Numbering (links b xs).out (component b xs).out.1 (zeroLabel b xs).out.2 :=
  (Strong.label_spec (Index.fin b.n) _ cap).1

include a pos p in
theorem jump {u v : Fin b.n} (m : (u,v) ∈ (links b xs).out) :
    Walk (rev (overlay xs)) (b.rep u.val) (b.rep v.val) 0 := by
  obtain ⟨x,y,h,e,f⟩ := (links_spec a pos _ _).mp m
  rw [e,f,p.left _ h.1,p.left _ h.2.1]
  exact a.division.edge_walk h

include a pos p in
theorem related (cap : b.n ≤ 2^k) {x y} (r : terminal xs x) (s : terminal xs y)
    (eq : (component b xs).out.2 x = (component b xs).out.2 y) :
    Walk (rev (overlay xs)) x y 0 := by
  rw [lookup p _ r,lookup p _ s] at eq
  let C (u : Fin b.n) := Walk (rev (overlay xs)) x (b.rep u.val) 0
  have c : C (p.id x r) := by dsimp [C,Ranked.id];rw [p.left _ r];exact .nil _
  have step (u v) (m : (u,v) ∈ (links b xs).out) (w : C u) : C v :=
    w.append (jump a p pos m)
  have q := (spec_zero (xs:=xs) cap).together _ _ eq C c step
  dsimp [C,Ranked.id] at q
  rwa [p.left _ s] at q

include p in
theorem component_dense (cap : b.n ≤ 2^k) (i) (lt : i < (component b xs).out.1) :
    ∃ x, terminal xs x ∧ (component b xs).out.2 x = i := by
  obtain ⟨u,e⟩ := (spec_zero (xs:=xs) cap).dense i lt
  obtain ⟨m,r⟩ := p.right u.val u.isLt
  exact ⟨_,m,(lookup p _ m).trans ((congrArg (zeroLabel b xs).out.2 (Fin.ext r)).trans e)⟩

noncomputable def classes (cap : b.n ≤ 2^k) :
    Diameter.Quotient a.division (component b xs).out.1 where
  label := (component b xs).out.2
  rep i := if h : i < (component b xs).out.1 then
    Classical.choose (component_dense p cap i h) else b.rep 0
  range x m := by
    rw [lookup p _ m]
    exact (spec_zero cap).bounded _
  image i lt := by
    rw [dite_eq_left lt]
    exact Classical.choose_spec (component_dense p cap _ lt)
  zero _ _ m n e := related a p pos cap m n e
  ordered x y e := by
    rw [lookup p _ e.1,lookup p _ e.2.1]
    apply (spec_zero cap).mono
    exact (links_spec a pos _ _).mpr ⟨x,y,e,rfl,rfl⟩

theorem component_count (cap : b.n ≤ 2^k) :
    (component b xs).out.1 ≤ b.n :=
  (spec_zero (xs:=xs) cap).size (Index.fin _)

end Diameter.Tiny
