module

public import Diameter.AnchorData

@[expose] public section

/-!
# One index per observed macro pattern

This serves all ordinary levels and the exceptional lists of the
top level. In particular an anchor of width one has just one possible
pattern, even with very large absolute distances.
-/

namespace Diameter.Cuts.Frame

open Envelope Names Minima Meter

structure Program (U : Type) where
  plan : Plan
  offer : U → Nat → Meter Plan.Request
  groups : Nat

variable {X U : Type} {b m k H : Nat} {f : X → Fin b → Int}
  {w : U → Fin b → Int} {c : Cuts b m} {i : Fin m} {l : Sheet X} {t : Sheet U}
  {S : Shared} {r : SheetRows} {y : Targets X}

structure Real (c : Cuts b m) (i : Fin m) (f : X → Fin b → Int)
    (w : U → Fin b → Int) (y : Targets X) (S : Shared) (r : SheetRows)
    (q : Program U) (time price : Nat) : Prop where
  complete : q.plan.Complete S r (complement c i f y) time
  query : ∀ u, ∃ score, Scores c i y f (w u) score ∧
    q.plan.Offered r.count score (q.offer u) q.groups price

def whole (c : Cuts b m) (i : Fin m) (t : Sheet U) (d : Nat) : Recipe :=
  ⟨c.segment i,t.value d⟩

def minima (c : Cuts b m) (i : Fin m) (l : Sheet X) (t : Sheet U) :=
  table l (whole c i t) t.count

theorem min_cost (c : Cuts b m) (i : Fin m) (l : Sheet X) (t : Sheet U) :
    (minima c i l t).work ≤ Minima.fee t.count l.count (c.len i) :=
  table_work _ (fun _ _ => show c.lastIndex i < c.len i by have := c.endIndex i;omega)
    (Nat.le_refl _)

theorem min_exact (left : l.Right (c.len i) (row c f i)) (t : Sheet U) {d : Nat}
    (hd : d < t.count) :
    Minima.Exact l (minima c i l t).out (row c f i) (whole c i t) d :=
  table_spec left _ hd (show c.lastIndex i < c.len i by have := c.endIndex i;omega)

def direct (c : Cuts b m) (i : Fin m) (y : Targets X) (l : Sheet X) (t : Sheet U) :
    Meter (Program U) :=
  let a := minima c i l t
  let plan : Plan := {
    bins := 1, ids := t.count, slots := t.count
    home := fun _ => ⟨0,by decide⟩
    live := fun _ => true
    norm := fun d j => value l a.out d (y.get j)
    stamp := fun _ _ z => unit z
  }
  let offer (u : U) (_ : Nat) : Meter Plan.Request :=
    let z := t.code u
    ⟨⟨0,z.tag,z.initial⟩,3⟩
  ⟨⟨plan,offer,1⟩,a.work+8⟩

theorem wholeWeight (right : t.Right (c.len i) (row c w i))
    (s : Small w H) (d : Nat) (h : d < t.count) :
    ∀ j, (c.segment i).In j → - (H : Int) ≤ t.value d j ∧ t.value d j ≤ (H : Int) := by
  obtain ⟨x,g⟩ := right.use d h
  intro j u
  rw [g j (indexIn.mp u),delta,row,row]
  have := s.low x (c.col i j)
  have := s.high x (c.col i j)
  have := s.low x (c.col i 0)
  have := s.high x (c.col i 0)
  omega

theorem direct_spec (data : Points c i f y S r H) (s : Small w H)
    (left : l.Right (c.len i) (row c f i)) (right : t.Right (c.len i) (row c w i)) :
    Real c i f w y S r (direct c i y l t).out 1 3 where
  complete := by
    constructor
    intro z
    let a := (direct c i y l t).out.plan
    refine ⟨fun _ _ => Nat.le_refl _,fun _ ok _ => ok.1,?_,?_⟩
    · intro d ok
      exact data.usable (a.bin_sub _ _) (fun _ => indexIn.mp)
        (wholeWeight right s d ok.1) (fun _ => (min_exact left t ok.1).minimum _)
    intro d e _ _ eq x _ y _
    change d = e at eq
    subst e;omega
  query u := by
    let g j := value l (minima c i l t).out (t.code u).tag (y.get j)+(t.code u).initial
    refine ⟨g,score ?_,⟨fun _ _ => Nat.le_refl _,fun _ _ => Nat.zero_lt_succ _,
      fun _ _ => ⟨right.mem _,rfl⟩,fun _ _ => rfl,fun _ _ _ _ => Nat.le_refl _,
      fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩⟩
    intro j _
    apply Window.minimum_shift _ ((min_exact left t (right.mem u)).minimum _)
    intro z h
    exact (right.read u _ (indexIn.mp h)).trans (Int.add_comm ..)

end Diameter.Cuts.Frame
