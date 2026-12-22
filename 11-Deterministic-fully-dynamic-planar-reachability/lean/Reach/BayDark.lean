module
public import Reach.BayDrawing

@[expose] public section

/-! An orbit with no pins survives unchanged inside a larger region. An empty orbit has no incident retained edges. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {A : Signal Nat} {K : Signal E} {I : F → F} {P : Sheet}
  {z : Signal E}

def Dark (p : Ends Nat E) (D : Ends F E) (a : Signal Nat) (k : Signal E) (t : F) :=
  ∀ x, inFace p D a t x → k x.1 = true

def Quiet (p : Ends Nat E) (D : Ends F E) (a : Signal Nat) (k : Signal E)
    (L : List E) (z : Signal E) :=
  ∀ t, Dark p D a k t → balance D (L.filter k) z t = false

theorem Atlas.quiet (h : Atlas p d r a k L i u j S) :
    Quiet p (relabel d i) a k L (volt p u S) := by
  obtain ⟨s,rfl,q⟩ := h.aligned
  intro t m
  rw [q.charge h]
  cases w : s.two
  · rw [s.choice.one w,plus_self]; rfl
  have n (b : Bool) : t ≠ s.f b := by
    intro e
    obtain ⟨x,r⟩ := s.choice.pair w b
    exact Bool.noConfusion (x.property.2.symm.trans (m x.val ⟨x.property.1,r.trans e.symm⟩))
  simp [plus,unit,n]

omit [DecidableEq E] [DecidableEq F] in
theorem ring_copy (h : Ring (spin r k) x w) (g : ∀ x ∈ w, k x.1 = true ∧ K x.1 = true) :
    Ring (spin r K) x w ∧ read K w = read k w := by
  have v : Line (spin r K) x x (w.map id) :=
    h.line.send (h:=id) (P:=fun x => x ∈ w) h.start (fun _ m => h.closed m)
      (by intro a m; simp [spin,move,(g a m).1,(g a m).2])
  rw [List.map_id] at v
  refine ⟨⟨v,h.start,h.once⟩,?_⟩
  apply congrArg (List.map Prod.fst)
  exact List.filter_congr (fun y m => (g y m).2.trans (g y m).1.symm)

theorem inherit_quiet (s : Log p d r a k L)
    (h : Region p d r I A K L) (e : ∀ x, a x = true → A x = true)
    (f : ∀ x, k x = true → K x = true)
    (q : Quiet p (relabel d I) A K L z) :
    Quiet p (relabel d s.index) a k L z := by
  intro t no
  have v := s.visits.visits t
  rw [←Words.local_parity,←Words.perm (s.region.incidence v)]
  rcases s.visits.order t with a|⟨x,g⟩
  · rw [a]; rfl
  have ok (y) (m : y ∈ s.rings t) := no y ((v.2 y).mp m)
  obtain ⟨b,l⟩ := ring_copy g (fun y m => ⟨ok y m,f _ (ok y m)⟩)
  have u := h.visits (j:=tag d I x) ⟨e _ ((v.2 _).mp g.start).1,rfl⟩ b
  rw [←l,Words.perm (h.incidence u),Words.local_parity]
  exact q _ (fun y d => f _ (ok y ((u.2 _).mpr d)))

end Reach.Bay
