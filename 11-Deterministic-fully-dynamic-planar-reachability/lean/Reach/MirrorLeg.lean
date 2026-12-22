module
public import Reach.Reattach

@[expose] public section

/-! Reversal of a first-return arc. The new arc starts at the
old successor. Its unmarked interior is read backwards. -/
namespace Reach.Tape
variable {X Y : Type} {f : X → X} {g : Y → Y} {h : X → Y} {P : PredV X}
    {B : PredV X} {C : PredV Y} {x y : X} {l : List X}

theorem leg_forward (q : Leg f B x y l) (live : P x) (next : ∀ a, P a → P (f a))
    (hop : ∀ a, P a → g (h a) = h (f a)) (hit : C (h y))
    (absent : ∀ a, P a → C (h a) → B a) : Leg g C (h x) (h y) (l.map h) := by
  obtain ⟨k,rfl,p⟩ := q
  have b := p.walk.send (next _ live) next hop
  rw [← hop _ live] at b
  refine ⟨_,rfl,b,hit,?_⟩
  rintro _ m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  exact fun u => p.openRun a t (absent _ (p.walk.live (next _ live) next _ t) u)

theorem leg_backward (q : Leg f B x y l) (live : P x) (next : ∀ a, P a → P (f a))
    (hop : ∀ a, P a → g (h (f a)) = h a) (hit : C (h x))
    (absent : ∀ a, P a → C (h a) → B a) :
    ∃ k, l = x :: k ∧ Leg g C (h y) (h x) (h y :: k.reverse.map h) := by
  obtain ⟨k,rfl,p⟩ := q
  have b := p.walk.invert (next _ live) next hop
  rw [hop _ live] at b
  refine ⟨_,rfl,_,rfl,b,hit,?_⟩
  rintro _ m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  have z := List.mem_reverse.mp t
  exact fun u => p.openRun a z (absent _ (p.walk.live (next _ live) next _ z) u)

end Reach.Tape
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

theorem mapped_read {w : List (Dart E)} (a : ∀ x, x ∈ w → R.live x) :
    read S.keep (w.map (mapSlot R u b)) = (read R.keep w).map u := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨eq,t⟩ := m.edge (a x (.head _))
    have h := ih (fun y z => a _ (.tail _ z))
    unfold read at *
    rw [List.map_cons,List.filter_cons,List.filter_cons,t]
    cases R.keep x.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,eq,h]

omit m in
theorem read_back (k : Signal E) (w : List (Dart E)) :
    read k w.reverse = (read k w).reverse := by
  simp [read,List.filter_reverse,List.map_reverse]

variable {g : R.X → R.X} {l : R.X → List (Dart J)}
    (c' : Compression (spin s S.keep) (newPins R u b) g l)
include c'

theorem forward (eq : b = false) (x : R.X) :
    g x = R.page.hop x ∧ gap S.keep l x = (gap R.keep R.page.arc x).map u := by
  have z := leg_forward (P := R.live) (R.page.compress.leg x) (R.active x)
    R.page.region.invariant (h := mapSlot R u b) (fun _ t => m.advance t eq)
      (show imageOf (newPins R u b) _ from ⟨R.page.hop x,rfl⟩) (fun _ t => (m.image_iff t).mp)
  obtain ⟨k,f⟩ := (c'.leg x).unique z
  exact ⟨c'.inject k,by rw [gap,f]; exact m.mapped_read (R.arc_live x)⟩

theorem backward (eq : b = true) (x : R.X) :
    g (R.page.hop x) = x ∧
      gap S.keep l (R.page.hop x) = (gap R.keep R.page.arc x).reverse.map u := by
  obtain ⟨w,a,t⟩ := leg_backward (P := R.live) (R.page.compress.leg x) (R.active x)
    R.page.region.invariant (h := mapSlot R u b) (fun _ t => m.retract t eq)
      (show imageOf (newPins R u b) _ from ⟨x,rfl⟩) (fun _ t => (m.image_iff t).mp)
  obtain ⟨k,f⟩ := (c'.leg (R.page.hop x)).unique t
  have live : ∀ y, y ∈ w.reverse → R.live y := by
    intro y z
    exact R.arc_live x y (by rw [a]; exact .tail _ (List.mem_reverse.mp z))
  have z := m.mapped_read live
  rw [read_back] at z
  have off := (m.edge (R.active (R.page.hop x))).2.trans (R.cut _)
  refine ⟨c'.inject k,?_⟩
  rw [gap,gap,f,a]
  unfold read at *
  rw [List.filter_cons,List.filter_cons,off,R.cut]
  exact z

end Mirror
end Reach.Tape
