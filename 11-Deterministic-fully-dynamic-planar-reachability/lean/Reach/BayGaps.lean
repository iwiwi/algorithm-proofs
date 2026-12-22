module
public import Reach.BayRaw
public import Reach.PanelFeed

@[expose] public section

/-! A reverse scan recovers all gap sums. A cut dart emits the accumulated bit, even if the gap is empty. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {s : Log p d r a k L}

open Words
abbrev Stream := Bool × List Bool
def stamp (D : Lookup) (T : Bits) (x : Nat) : Option Bool :=
  if keep (get D x) then some (value T (edge (get D x))) else none

def tick (x : Option Bool) (s : Stream) : Stream :=
  match x with
  | some b => (b ^^ s.1,s.2)
  | none => (false,s.1::s.2)

def run (D : Lookup) (T : Bits) (L : List Nat) (s : Stream) :=
  (L.map (stamp D T)).foldr tick s

def gaps (S : Sheet) (b : Bool) :=
  (run (directory S) (raw S) (take (rings S) b) (false,[])).2

omit [DecidableEq E] [DecidableEq F] in
theorem run_append (D T L M s) :
    run D T (L++M) s = run D T L (run D T M s) := by simp [run]

omit [DecidableEq E] [DecidableEq F] in
theorem Input.go (h : Input p r a k u j S) (T : Bits) (v : List Bool)
    (l : ∀ x ∈ w, live p a x ∧ k x.1 = true) :
    run (directory S) T (w.map j) (false,v) = (parity (Tape.read k w) (value T ∘ u),v) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨m,b⟩ := l x (.head _)
    change tick (stamp _ _ _) (run _ _ (w.map j) _) = _
    rw [ih (fun z q => l z (.tail _ q)),stamp,h.read m]
    simp [keep,form,b,tick,edge,Tape.read,parity]

omit [DecidableEq E] in
theorem Input.gap (h : Input p r a k u j S) (T : Bits) (v : List Bool)
    (s : Log p d r a k L) (x : Pin p a k) :
    run (directory S) T ((s.arc x).map j) (false,v) =
      (false,parity (Tape.gap k s.arc x) (value T ∘ u)::v) := by
  obtain ⟨w,e,t⟩ := s.compress.leg x
  have q : ∀ y ∈ w, live p a y ∧ k y.1 = true := by
    intro y m
    have z := arc_live s x (by rw [e]; exact .tail _ m : y ∈ s.arc x)
    refine ⟨z,?_⟩
    cases f : k y.1
    · exact False.elim (t.openRun y m ((s.pins.labels y).mpr ⟨z,f⟩))
    rfl
  obtain ⟨b,u⟩ := s.pins.inside x
  rw [Tape.gap,e]
  change tick (stamp _ _ _) (run _ _ (w.map j) _) = _
  rw [h.go _ _ q,stamp,h.read b]
  simp [form,keep,u,tick,Tape.read]

omit [DecidableEq E] in
theorem Match.gaps (h : Match s S j) (q : Input p r a k u j S) (b : Bool) :
    Bay.gaps S b = signals (value (raw S) ∘ u) (s.intervals b) := by
  have g (v : List (Pin p a k)) :
      run (directory S) (raw S) ((v.flatMap s.arc).map j) (false,[]) =
        (false,signals (value (raw S) ∘ u) (v.map (gap k s.arc))) := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.flatMap_cons,List.map_append,run_append,ih,q.gap]
      rfl
  rw [Bay.gaps,h.equal,placed,g]
  rfl

end Reach.Bay
