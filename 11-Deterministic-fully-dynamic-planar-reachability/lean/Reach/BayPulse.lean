module
public import Reach.BayTracks

@[expose] public section

/-! A DFS path changes face charge exactly at its two ends. The parity signal uses actual edge names, including repeated traversals. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

def parityAt (v : List Nat) (x : Nat) := Words.parity v (unit x)
def induced (u : E → Nat) (v : List Nat) : Signal E := parityAt v ∘ u

theorem induced_cons (h : Inject u) (e : E) (v) :
    induced u (u e::v) = plus (unit e) (induced u v) := by
  funext y
  have s : u e = u y ↔ y = e := ⟨fun a => (h a).symm,fun t => congrArg u t.symm⟩
  simp [induced,parityAt,Words.parity,unit,s,plus]

def crossing (D : Lookup) (A : DF.State) (n : Nat) :=
  if jump D (DF.par A n) = n then none else some (edge (get D n))

def changes (S : Sheet) (n m : Nat) :=
  (route S n m).filterMap (crossing (directory S) (search S n))

namespace Atlas
variable (h : Atlas p d r a k L i u j S)
include h

omit [DecidableEq E] in
theorem parent {A : DF.State} (q : DF.Forest A (tracks S)) (e : DF.child A n m) :
    ∃ x y, live p a x ∧ live p a y ∧ j x = n ∧ j y = m ∧ track r k x y := by
  obtain ⟨x,y,l,p,t,v⟩ := h.tracks.mp (q.parent_edge e).2.2
  exact ⟨x,y,l,h.extend l v,p,t,v⟩

theorem one_step {n : Nat} (ch : DF.child (search S n) (j x) (j y))
    (p' : Path (DF.child (search S n)) n (j x)) (v : live p a x)
    (t : track r k x y) :
    balance (relabel d i) (L.filter k) (induced u (changes S n (j y))) =
      plus (balance (relabel d i) (L.filter k) (induced u (changes S n (j x))))
        (plus (unit (tag d i x)) (unit (tag d i y))) := by
  have e : route S n (j y) = j y :: route S n (j x) := by
    rw [route_eq,route_eq]
    exact Chase.follow_step (DF.inspected ..) p' ch
  rw [changes,e,List.filterMap_cons,crossing,ch.2.1,h.hop v]
  by_cases w : j (spin r k x) = j y
  · obtain rfl := h.names w
    have a : tag d i (spin r k x) = tag d i x :=
      face_stays h.land.rot h.land.classify h.land.labels _
    rw [ite_eq_left rfl,a,plus_self,right_zero]; rfl
  rw [ite_eq_right w,h.read (h.extend v t)]
  obtain ⟨b,rfl⟩ := t.resolve_left (fun p => w (congrArg j p))
  change balance _ _ (induced u (u x.1 :: changes S n (j x))) = _
  rw [induced_cons h.edges,Flux.sum,
    pulse _ h.land.plane.distinct (List.mem_filter.mpr ⟨h.land.labels _,b⟩),
    column_pair (ends (relabel d i) x),swap]
  rfl

theorem charges (v : live p a x) (q : Path (DF.child (search S (j x))) (j x) n) :
    ∃ y, live p a y ∧ j y = n ∧ balance (relabel d i) (L.filter k)
      (induced u (changes S (j x) n)) = plus (unit (tag d i x)) (unit (tag d i y)) := by
  induction q with
  | nil =>
    refine ⟨x,v,rfl,?_⟩
    have e : route S (j x) (j x) = [] := by
      rw [route_eq]; exact Chase.follows ⟨.stop _,rfl,by simp⟩
    rw [plus_self,changes,e]
    exact no_flow _ _ _ (fun _ _ => rfl)
  | @step a b st z ih =>
    obtain ⟨t,mt,rfl,eq⟩ := ih
    obtain ⟨w,y,_,l,e,rfl,g⟩ := h.parent (DF.inspected ..) z
    obtain rfl := h.names e
    refine ⟨y,l,rfl,?_⟩
    rw [h.one_step z st mt g,eq,combine]

theorem pulse_path (v : live p a x) (w : live p a y) :
    balance (relabel d i) (L.filter k) (induced u (changes S (j x) (j y))) =
      plus (unit (tag d i x)) (unit (tag d i y)) := by
  obtain ⟨z,_,e,r⟩ := h.charges v (h.reached v w)
  rwa [h.names e] at r

end Atlas

end Reach.Bay
