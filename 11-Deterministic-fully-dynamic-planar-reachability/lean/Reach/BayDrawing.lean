module
public import Reach.BayVoltage

@[expose] public section

/-! Uniform drawing correctness. The actual edge directions can change without invalidating the computed geometry. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

open Signs Words Contours
variable {G : Net Nat}

omit [DecidableEq E] [DecidableEq F] in
theorem disk_rel (v : Sym G) (h : Respects G L p zero) :
    InGraph (plain G) p L ∧ G = separate (plain G) := by
  have z {a b} (e : G a b) : a.2 = b.2 := by
    obtain ⟨_,_,_,t⟩ := h _ _ e
    simpa [zero] using t
  constructor
  · rintro a b ⟨u,w,g⟩
    obtain ⟨e,m,t,_⟩ := h _ _ g
    exact ⟨e,m,t⟩
  funext a b
  apply propext
  refine ⟨fun g => ⟨⟨_,_,g⟩,z g⟩,?_⟩
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  rintro ⟨⟨x,y,e⟩,rfl : c = d⟩
  obtain rfl : x = y := z e
  cases x <;> cases c
  · exact e
  · exact v _ _ e
  · exact v _ _ e
  exact e

theorem Atlas.drawn (h : Atlas p d r a k L i u j S)
    (v : Sym G) (w : Respects G (L.filter k) p (volt p u S)) :
    Drawn (view S) (terminals p a k) G := by
  obtain ⟨s,rfl,q⟩ := h.aligned
  rw [q.view h.toInput]
  cases m : s.two
  · rw [volt_disk p u ((q.split h.toInput).trans m)] at w
    obtain ⟨r,t⟩ := disk_rel v w
    exact t.symm ▸ disk_geometry (s.disk m) r
  obtain ⟨b,c⟩ := s.chart m
  obtain ⟨z,d⟩ := normalize_both h.land.plane c (q.wired h m)
  rw [q.volt_normal h.toInput m] at w
  exact geometry h.land.plane d w

theorem Atlas.frame (h : Atlas p d r a k L i u j S) :
    Fitted (view S) (terminals p a k) := by
  obtain ⟨s,_,q⟩ := h.aligned
  rw [q.view h.toInput]; exact s.term

end Reach.Bay
