module
public import Reach.BayToggle

@[expose] public section

/-! The two addresses used to launch the search come from the numeric contour traces. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {s : Log p d r a k L}

def splitFace (S : Sheet) := !(take (borders S) true).isEmpty
def start (S : Sheet) (b : Bool) := (take (rings S) b).headD 0
def raw (S : Sheet) : Bits :=
  if splitFace S then pulses (changes S (start S false) (start S true)) else .tip

omit [DecidableEq E] in
theorem Match.split (h : Match s S j) (g : Input p r a k u j S) : splitFace S = s.two := by
  have e := h.two g
  unfold splitFace
  cases t : take (borders S) true <;> cases v : s.two <;> simp_all

omit [DecidableEq E] in
theorem Match.hit (h : Match s S j) (e : s.two = true) (b : Bool) :
    ∃ x, live p a x ∧ tag d s.index x = s.f b ∧ start S b = j x := by
  have y : s.band b ≠ [] := assigned_both s.choice s.order e b
  have w : s.band b = s.seq (s.f b) := by simp [Survey.band,rows,e]
  have l : placed s b ≠ [] := by
    intro q
    have z := placed_pins s b
    simp [q,marks,y] at z
  have v : placed s b = s.rings (s.f b) := by
    rw [placed,w,←s.expand _ (w ▸ y)]
  obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ l
  have z : start S b ∈ (placed s b).map j := by
    rw [start,h.equal]
    exact headD_member (List.mem_map_of_mem m) _
  obtain ⟨x,r,c⟩ := List.mem_map.mp z
  rw [v] at r
  exact ⟨x,((s.visits.visits _).2 _ |>.mp r).1,((s.visits.visits _).2 _ |>.mp r).2,c.symm⟩

def Traceable (S : Sheet) := splitFace S = true → Route S (start S false) (start S true)

theorem Atlas.traceable (h : Atlas p d r a k L i u j S) : Traceable S := by
  obtain ⟨s,_,g⟩ := h.aligned
  intro e
  rw [g.split h.toInput] at e
  obtain ⟨x,v,_,l⟩ := g.hit e false
  obtain ⟨y,w,_,m⟩ := g.hit e true
  rw [l,m]; exact ⟨h.reached v w,h.nodes⟩

theorem Match.balance (g : Match s S j) (h : Atlas p d r a k L s.index u j S)
    (e : s.two = true) : Flux.balance (relabel d s.index) (L.filter k) (value (raw S) ∘ u) =
      plus (unit (s.f false)) (unit (s.f true)) := by
  obtain ⟨x,v,l,z⟩ := g.hit e false
  obtain ⟨y,w,m,q⟩ := g.hit e true
  rw [raw,g.split h.toInput,e,ite_eq_left rfl,z,q,← l,← m]
  rw [show ∀ L, value (pulses L) = parityAt L from fun _ => funext (toggle_get _)]
  exact h.pulse_path v w

omit [DecidableEq E] [DecidableEq F] in
theorem raw_one (e : splitFace S = false) : value (raw S) = zero := by
  funext x; simp [raw,e,value,Tree.tip_get,zero]

end Reach.Bay
