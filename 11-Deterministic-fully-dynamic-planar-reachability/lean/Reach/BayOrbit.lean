module
public import Reach.BaySheet
public import Reach.ChaseTable

@[expose] public section

/-! Tracing a single visible orbit in the encoded permutation, starting exactly at a pin. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

def tag (d : Ends F E) (i : F → F) (x : Dart E) := site (relabel d i) x

def marked (p : Ends Nat E) (a : Signal Nat) (k : Signal E) (d : Ends F E) (i : F → F) (t : F) :=
  ∃ x, unglued p a k x ∧ tag d i x = t

structure Atlas (p : Ends Nat E) (d : Ends F E) (r : Dart E → Dart E)
    (a : Signal Nat) (k : Signal E) (L : List E) (i : F → F)
    (u : E → Nat) (j : Dart E → Nat) (S : Sheet) : Prop extends Input p r a k u j S where
  land : Region p d r i a k L
  faces : ∃ W : List F, Universe W
  thin : Budget (marked p a k d i) 2
  diff : ∀ x y, unglued p a k x → unglued p a k y → site p x = site p y → x = y

def orbit (D : Lookup) (x : Nat) := x :: Chase.walk D next blank (jump D x) x

theorem orbit_eq (D : Lookup) (x : Nat) : orbit D x = Chase.around (jump D) x :=
  congrArg (List.cons _) (Chase.walk_eq D next blank _ _)
def scan (D : Lookup) (l : List Nat) :=
  match l with
  | [] => []
  | x::_ => orbit D x

def Works (S : Sheet) :=
  ∀ n ∈ pins S, Ring (jump (directory S)) n (orbit (directory S) n) ∧
    orbit (directory S) n ⊆ slots S

namespace Atlas
variable (h : Atlas p d r a k L i u j S)
include h

theorem runs (v : live p a x) :
    ∃ w, Ring (spin r k) x w ∧ Visits p (relabel d i) a (tag d i x) w ∧
      orbit (directory S) (j x) = w.map j ∧ Ring (jump (directory S)) (j x) (w.map j) := by
  obtain ⟨w,r⟩ := exists_ring _ (spin_inj h.land.rot k) _ (all_slots h.land.labels) x
  have t := h.land.visits (j:=tag d i x) ⟨v,rfl⟩ r
  have z := Chase.ring_map (G:=jump (directory S)) r h.names
    (fun _ e => h.hop ((t.2 _).mp e).1)
  exact ⟨w,r,t,(orbit_eq ..).trans (Chase.circle z),z⟩

theorem works : Works S := by
  intro n v
  obtain ⟨x,w,rfl⟩ := (h.pin _).mp v
  obtain ⟨t,_,c,e,g⟩ := h.runs w.1
  rw [e]
  refine ⟨g,?_⟩
  intro y m
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
  exact (h.slot _).mpr ⟨_,((c.2 _).mp mem).1,rfl⟩

theorem same (v : live p a x) :
    j y ∈ orbit (directory S) (j x) ↔ live p a y ∧ tag d i y = tag d i x := by
  obtain ⟨_,_,c,e,_⟩ := h.runs v
  rw [e,pull h.names,c.2]
  rfl

end Atlas

omit [DecidableEq E] [DecidableEq F] in
theorem Works.orbit_size (q : Works S) (h : n ∈ pins S) : (orbit (directory S) n).length ≤ S.length :=
  Nat.le_trans (Same.smaller (q n h).1.once (q n h).2) (Nat.le_of_eq (List.length_map _))

omit [DecidableEq E] [DecidableEq F] in
theorem Works.size (q : Works S) {l : List Nat} (v : l ⊆ pins S) :
    (scan (directory S) l).length ≤ S.length := by
  cases l
  · exact Nat.zero_le _
  exact q.orbit_size (v (.head _))

end Reach.Bay
