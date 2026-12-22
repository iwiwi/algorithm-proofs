module
public import Reach.ChaseTree

@[expose] public section

/-! Connectivity of the directed dart search. Steps use either a face successor or the reverse dart of a retained edge. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]

def out (w : Row) : Wave.Arcs :=
  (w.1,next w)::(if keep w then [(w.1,mate w)] else [])
def tracks (S : Sheet) := S.flatMap out
def search (S : Sheet) (n : Nat) := DF.visit (tracks S) [n]
def route (S : Sheet) (n m : Nat) :=
  Chase.walk (search S n).1 Prod.fst (0,0,0) m n

theorem route_eq (S : Sheet) (n m : Nat) :
    route S n m = Chase.follow (DF.par (search S n)) m n :=
  Chase.walk_eq _ _ _ _ _

omit [DecidableEq E] [DecidableEq F] in
theorem Input.tracks (h : Input p r a k u j S) :
    Wave.arc (Bay.tracks S) n m ↔ ∃ x y, live p a x ∧ j x = n ∧ j y = m ∧ track r k x y := by
  rw [Wave.arc,Bay.tracks,List.mem_flatMap]
  constructor
  · rintro ⟨t,z,b⟩
    obtain ⟨x,w,rfl⟩ := (h.rows _).mp z
    rcases List.mem_cons.mp b with g|g
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨x,_,w,rfl,rfl,.inl rfl⟩
    split at g
    · rename_i c
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
      exact ⟨x,_,w,rfl,rfl,.inr ⟨c,rfl⟩⟩
    contradiction
  rintro ⟨x,y,t,rfl,rfl,e⟩
  refine ⟨_,h.row t,?_⟩
  rcases e with rfl|⟨d,rfl⟩
  · exact .head _
  exact .tail _ (by simp [form,mate,keep,d]; exact .head _)

namespace Atlas
variable (h : Atlas p d r a k L i u j S)
include h

omit [DecidableEq E] in
theorem extend (e : live p a x) (v : track r k x y) : live p a y := by
  rcases v with rfl|⟨w,rfl⟩
  · exact h.land.invariant _ e
  exact h.land.kept (twin x) w

omit [DecidableEq E] in
theorem along (e : live p a x) (t : Path (track r k) x y) :
    live p a y ∧ Path (Wave.arc (tracks S)) (j x) (j y) := by
  induction t with
  | nil => exact ⟨e,.nil⟩
  | step _ a ih =>
    exact ⟨h.extend ih.1 a,ih.2.step (h.tracks.mpr ⟨_,_,ih.1,rfl,rfl,a⟩)⟩

omit [DecidableEq E] in
theorem reached (v : live p a x) (w : live p a y) :
    Path (DF.child (search S (j x))) (j x) (j y) :=
  Chase.reaches_root (G:=tracks S) rfl (Chase.visited
    (h.along v (travel_tree h.land.rot (h.land.connected _ _ v w))).2)

omit [DecidableEq E] in
theorem nodes : Chase.Nodes (tracks S) (slots S) := by
  intro n m t
  obtain ⟨x,y,v,_,rfl,q⟩ := h.tracks.mp t
  exact (h.slot _).mpr ⟨y,h.extend v q,rfl⟩

end Atlas

def Route (S : Sheet) (n m : Nat) :=
  Path (DF.child (search S n)) n m ∧ Chase.Nodes (tracks S) (slots S)

omit [DecidableEq E] [DecidableEq F] in
theorem Route.sub (h : Route S n m) : route S n m ⊆ slots S := by
  rw [route_eq]
  exact Chase.subset_nodes (DF.inspected ..) h.1 h.2

omit [DecidableEq E] [DecidableEq F] in
theorem Route.length (h : Route S n m) : (route S n m).length ≤ S.length := by
  have d : (route S n m).Nodup := by
    rw [route_eq]; exact (Chase.chain (DF.inspected ..) h.1).2.1
  exact Nat.le_trans (Same.smaller d h.sub) (Nat.le_of_eq (List.length_map _))

end Reach.Bay
