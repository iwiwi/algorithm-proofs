module
public import Reach.BayLog

@[expose] public section

/-! Projection of the two computed walks onto physical terminal labels, with exactly the induced order and cut. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {s : Log p d r a k L}

def markAt (D : Lookup) (n : Nat) := !keep (get D n)
def pointAt (D : Lookup) (n : Nat) := src (get D n)
def labels (D : Lookup) (L : List Nat) := (L.filter (markAt D)).map (pointAt D)
def points (D : Lookup) (P : Pair) := (labels D P.1,labels D P.2)
def borders (S : Sheet) := points (directory S) (rings S)
def view (S : Sheet) := frame (take (borders S))

omit [DecidableEq E] [DecidableEq F] in
theorem take_points (D : Lookup) (P : Pair) (b) : take (points D P) b = labels D (take P b) := by
  cases b <;> rfl

omit [DecidableEq E] [DecidableEq F] in
theorem Input.labels (h : Input p r a k u j S) (l : ∀ x ∈ w, live p a x) :
    Bay.labels (directory S) (w.map j) = (marks k w).map (site p) := by
  unfold Bay.labels
  rw [List.filter_map,List.map_map]
  have e : (markAt (directory S) ∘ j) = fun x => markAt (directory S) (j x) := rfl
  rw [e]
  have d : w.filter (fun x => markAt (directory S) (j x)) = marks k w := by
    apply List.filter_congr
    intro x m
    rw [markAt,h.read (l x m)]
    rfl
  rw [d]
  apply List.map_congr_left
  intro x m
  rw [Function.comp_apply,pointAt,h.read (l x (List.mem_filter.mp m).1)]
  rfl

omit [DecidableEq E] in
theorem Match.order (h : Match s S j) (g : Input p r a k u j S) (b) :
    take (borders S) b = places (anchor p (embed p a k)) s.band b := by
  rw [borders,take_points,h.equal,g.labels (fun _ m => placed_live s m),placed_pins,List.map_map]
  rfl

omit [DecidableEq E] in
theorem Match.view (h : Match s S j) (g : Input p r a k u j S) :
    Bay.view S = s.view :=
  congrArg frame (funext (h.order g))

omit [DecidableEq E] in
theorem Match.nodup (h : Match s S j) (g : Input p r a k u j S) (b : Bool) :
    (take (borders S) b).Nodup := by
  rw [h.order g]; exact s.seating.indexed _

omit [DecidableEq E] in
theorem Match.two (h : Match s S j) (g : Input p r a k u j S) :
    (take (borders S) true ≠ []) ↔ s.two = true := by
  simp only [h.order g,places,ne_eq,List.map_eq_nil_iff]
  constructor
  · intro e
    cases t : s.two
    · simp [Survey.band,rows,t] at e
    rfl
  exact fun u => assigned_both s.choice s.order u true

omit [DecidableEq E] [DecidableEq F] in
theorem Works.short (q : Works S) (b) : (take (borders S) b).length ≤ S.length := by
  rw [borders,take_points,labels,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (q.bound b)

end Reach.Bay
