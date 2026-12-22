module
public import Reach.BayGear

@[expose] public section

/-! The voltage used by the program always has the required face charges, even with zero or one occupied face. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {s : Log p d r a k L}

open Words
noncomputable def volt (p : Ends Nat E) (u : E → Nat) (S : Sheet) : Signal E :=
  fun e => measure S (u e) (p e).1 (p e).2
def terminals (p : Ends Nat E) (a : Signal Nat) (k : Signal E) :=
  imageOf (anchor p (embed p a k))

omit [DecidableEq E] [DecidableEq F] in
theorem measured (u : E → Nat) (S : Sheet) (x : Dart E) :
    measure S (u x.1) (site p x) (site p (twin x)) = volt p u S x.1 := by
  unfold volt measure
  rw [←delta_pair (ends p x)]
  rfl

omit [DecidableEq E] [DecidableEq F] in
theorem volt_disk (p : Ends Nat E) (u : E → Nat) (t : splitFace S = false) :
    volt p u S = zero := by funext e; simp [volt,measure,t,zero]

omit [DecidableEq E] in
theorem Match.volt_normal (g : Match s S j) (h : Input p r a k u j S)
    (t : s.two = true) :
    volt p u S = plus (value (raw S) ∘ u) (delta p (switches s.view (Bay.gaps S))) := by
  funext e; rw [volt,measure,g.split h,t,ite_eq_left rfl,adjust,g.view h]; rfl

theorem Match.wired (g : Match s S j) (h : Atlas p d r a k L s.index u j S)
    (t : s.two = true) :
    Wired (relabel d s.index) (L.filter k) s.f s.intervals (value (raw S) ∘ u) (Bay.gaps S) :=
  ⟨g.balance h t,g.gaps h.toInput⟩

theorem Match.charge (g : Match s S j) (h : Atlas p d r a k L s.index u j S) :
    Flux.balance (relabel d s.index) (L.filter k) (volt p u S) =
      plus (unit (s.f false)) (unit (s.f true)) := by
  cases t : s.two
  · rw [volt_disk _ _ ((g.split h.toInput).trans t),s.choice.one t,plus_self]
    exact no_flow _ _ _ (fun _ _ => rfl)
  rw [g.volt_normal h.toInput t,Flux.sum,h.land.plane.rotation.switch,right_zero,g.balance h t]

omit [DecidableEq E] [DecidableEq F] in
theorem term {v : Nat} : terminals p a k v ↔ ∃ x, unglued p a k x ∧ site p x = v :=
  ⟨fun ⟨x,t⟩ => ⟨x.val,x.property,t⟩,fun ⟨x,l,t⟩ => ⟨⟨x,l⟩,t⟩⟩

end Reach.Bay
