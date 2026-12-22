module
public import Reach.SkipEdge

@[expose] public section

/-! Separate the bit semantics of an ordered update from changes of undirected support. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

def inert (X Y : Graph n) := ∀ u v, u ≠ v → (X u v ↔ Y u v)
def alters (X Y : Graph n) (x y : Fin n) :=
  ∀ u v, (u,v) ≠ (x,y) → (X u v ↔ Y u v)

theorem reverse_change (d : alters X Y x y) : alters Y X x y :=
  fun _ _ e => (d _ _ e).symm

theorem change_support (d : alters X Y x y) (u v)
    (p : (u,v) ≠ (x,y)) (q : (u,v) ≠ (y,x)) : ground X u v ↔ ground Y u v :=
  and_congr_right (fun _ => or_congr (d _ _ p)
    (d _ _ (fun e => q (congrArg Prod.swap e))))

theorem unchanged_support (d : inert X Y) : ground X = ground Y := by
  funext u v
  apply propext
  exact and_congr_right fun k => or_congr (d _ _ k) (d _ _ k.symm)

theorem gains_of_change (d : alters X Y x y) (p : ¬ ground X x y)
    (q : ground Y x y) : Gains X Y x y := by
  have o {u v} (e : ground X u v) : (u,v) ≠ (x,y) ∧ (u,v) ≠ (y,x) := by
    constructor
    · intro r; cases r; exact p e
    intro r; cases r; exact p (ground_both X e)
  refine ⟨p,q,?_,?_,?_⟩
  · rintro ⟨u,v⟩ g
    exact (change_support d _ _ (o g).1 (o g).2).mp g
  · rintro ⟨u,v⟩ g
    by_cases w : (u,v) = (x,y) ∨ (u,v) = (y,x)
    · exact .inr w
    exact .inl ((change_support d _ _ (fun e => w (.inl e)) (fun e => w (.inr e))).mpr g)
  intro e g
  exact d _ _ (o g).1

inductive Event (X Y : Graph n) (x y : Fin n) : Prop where
  | idle : inert X Y → Event X Y x y
  | flag : ground X x y → ground X = ground Y → alters X Y x y → Event X Y x y
  | add : Gains X Y x y → Event X Y x y
  | drop : Gains Y X x y → Event X Y x y

theorem event_of_change (d : alters X Y x y) : Event X Y x y := by
  by_cases l : ground X x y
  · by_cases k : ground Y x y
    · apply Event.flag l _ d
      funext u v
      apply propext
      by_cases p : (u,v) = (x,y)
      · cases p; exact iff_of_true l k
      by_cases q : (u,v) = (y,x)
      · cases q; exact iff_of_true (ground_both X l) (ground_both Y k)
      exact change_support d _ _ p q
    exact .drop (gains_of_change (reverse_change d) k l)
  by_cases k : ground Y x y
  · exact .add (gains_of_change d l k)
  apply Event.idle
  intro u v n
  by_cases p : (u,v) = (x,y)
  · cases p
    exact iff_of_false (fun e => l ⟨n,.inl e⟩) (fun e => k ⟨n,.inl e⟩)
  exact d _ _ p

theorem event (X : Graph n) (o : Op n) : Event X (after X o) o.a o.b := by
  apply event_of_change
  intro u v i
  cases o with
  | mk t a b =>
    have l : ¬(u = a ∧ v = b) := fun h => i (Prod.ext h.1 h.2)
    cases t <;> simp [after,l]

def copy (a : Layout X) (p : ground X = ground Y) : Layout Y where
  r := a.r
  a := a.a
  top := by
    have k := a.top
    unfold valid used part at *
    rwa [p] at k
  slots := by
    have k := a.slots
    unfold addresses live at *
    rwa [p] at k

theorem idle_step (a : Layout X) (k : inert X Y) :
    PlaneSteps a.atlas (copy a (unchanged_support k)).atlas 0 := by
  have t : Steady a (copy a (unchanged_support k)) := ⟨unchanged_support k,fun _ _ => rfl⟩
  exact t.unchanged (fun _ m => k _ _ m.1) (fun _ _ => rfl)

theorem flag_step (a : Layout X) (e : ground X x y) (p : ground X = ground Y)
    (d : alters X Y x y) : PlaneSteps a.atlas (copy a p).atlas 3 := by
  have t : Local a (copy a p) x := by
    refine ⟨⟨p,fun _ _ => rfl⟩,fun f _ m => ⟨d _ _ ?_,rfl⟩⟩
    intro q
    change f = (x,y) at q
    subst f
    exact m .nil
  exact t.toggle e (fun f _ i _ => d _ _ i) (fun _ _ => rfl)

end Reach.Rotation
