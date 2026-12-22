module
public import Reach.BayPrefix

@[expose] public section

/-! A stored index for the contour and the normalized voltage of any physical row. Nothing about directions is required. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

abbrev Prefix := Bool × Bits
abbrev Gear := Index × Bool × Bits × Prefix × Prefix

def gear (S : Sheet) : Gear :=
  (seatsOf S,splitFace S,raw S,cache (gaps S false),cache (gaps S true))
def adjust (S : Sheet) := Words.switches (view S) (gaps S)
def measure (S : Sheet) (e x y : Nat) : Bool :=
  if splitFace S then (value (raw S) e ^^ (adjust S x ^^ adjust S y)) else false

structure Usable (S : Sheet) : Prop where
  works : Works S
  trace : Traceable S
  once : ∀ b, (take (borders S) b).Nodup

theorem Atlas.usable [DecidableEq E] [DecidableEq F] {S : Sheet}
    (h : Atlas p d r a k L i u j S) : Usable S := by
  obtain ⟨s,_,g⟩ := h.aligned
  exact ⟨h.works,h.traceable,g.nodup h.toInput⟩

theorem make_prefix (s : Quick Γ S) (t : Quick Γ (fun i => raw (S i)))
    (l : bounded Γ.size (fun i => (S i).length)) (e : ∀ i, Works (S i)) (b : Bool) :
    Makes Γ (fun i => cache (gaps (S i) b)) (fun i => (S i).length) := by
  apply (make_gaps s t e b).join
  intro J Δ π p a
  exact (make_cache a ((p.small l).le (fun _ => short_gaps (e _) b))).relax
    (fun _ => short_gaps (e _) b)

theorem make_gear (s : Quick Γ S) (l : bounded Γ.size (fun i => (S i).length))
    (e : ∀ i, Usable (S i)) : Makes Γ (fun i => gear (S i)) (fun i => (S i).length) := by
  have w i := (e i).works
  apply (make_seats s l w).pair
  apply (make_split s w).pair
  apply (make_raw s l w (fun _ => (e _).trace)).join
  intro J Δ π p a
  exact (a.cost _).pair ((make_prefix (p.get s) a (p.small l) (fun _ => w _) false).pair
    (make_prefix (p.get s) a (p.small l) (fun _ => w _) true))

theorem read_gear (q : Quick Γ (fun i => gear (S i))) (e : ∀ i, Usable (S i)) :
    Sweeps.Nav Γ (fun i => view (S i)) := nav q.first (fun _ => (e _).once)

theorem fast_adjust (q : Quick Γ (fun i => gear (S i))) (e : ∀ i, Usable (S i)) :
    Access Γ (fun i => adjust (S i)) := by
  intro J Δ π x v t
  have r := (read_gear q e).rank _ _ _ v t
  have a := (read_gear q e).side _ _ _ v t
  have z := v.get q.second.second.second
  apply (a.ifTrue (fast_prefix (v:=fun j => gaps (S (π j)) true) z.second r)
    (fast_prefix (v:=fun j => gaps (S (π j)) false) z.first r)).congr
  intro j
  simp only [adjust,Words.switches]
  cases (view (S (π j))).side (x j) <;> rfl

theorem fast_measure (q : Quick Γ (fun i => gear (S i))) (e : ∀ i, Usable (S i))
    (w : Quick Γ n) (l : Quick Γ x) (r : Quick Γ y) :
    Quick Γ (fun i => measure (S i) (n i) (x i) (y i)) := by
  have a : Access Γ (fun i => adjust (S i)) := fast_adjust q e
  exact q.second.first.ifTrue (Sweeps.xor_fast (fast_value q.second.second.first w)
    (Sweeps.xor_fast (a.atArg l) (a.atArg r))) (flag _ false)

end Reach.Bay
