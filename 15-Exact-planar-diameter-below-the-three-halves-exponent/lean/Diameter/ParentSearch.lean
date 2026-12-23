module

public import Diameter.LeafNames

@[expose] public section

/-!
# Searching a parent for the ports of one child
-/

namespace Diameter.Opening.Compact

open Planar.QCircuit Meter

variable {X Y F : Type} {G : Layout X Y} {v : Patch G} {face : Y → F}
  {n h f k z t R : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {xs : List (Tiny.Data o.Point)}

variable (S : G.Sphere face n h f) (q : Compact v face n o k)
  (back : o.Point → Live o v) (bonus : Reward o.Point) (d : Tiny.Data o.Point)

def searchLeaf [Inhabited o.Point] : Meter (Records o.Point) :=
  if d.points.isEmpty then ⟨[],1⟩
  else
    let a := array d.ports (fun x => q.toward (back x))
    (d.issue bonus q.vs.ix Live.place back (fun x i => q.read (Meter.read a.out i).out x)).add
      (a.work+4)

noncomputable def searchLeafFee (z t R : Nat) :=
  1+(Seeded.cost v.p.h (Live.cap v) k+3)*t+4+Tiny.Data.issueFee q.vs.n k z t R

variable {d back}

include S in
theorem searchLeaf_spec [Inhabited o.Point]
    (a : Tiny.World o.original xs) (metric : Realizes o.original δ) (faith : o.Exact)
    (room : v.p.h+Live.cap v < 2^k) (m : d ∈ xs) (size : d.Size z t R)
    (left : ∀ x ∈ d.points, Live.place (back x) = x)
    (right : ∀ x, back (Live.place x) = x) :
    let w := q.searchLeaf back bonus d
    Records.Valid (score δ bonus) w.out (d.needs (Live.place (u:=v))) ∧
      w.work ≤ q.searchLeafFee z t R ∧ w.out.length ≤ q.vs.n := by
  dsimp only [searchLeaf]
  split
  next empty =>
    have e : d.points = [] := List.isEmpty_iff.mp empty
    refine ⟨Records.empty ?_,Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_trans
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)),Nat.zero_le _⟩
    intro x y p
    have := p.2
    rw [e] at this
    contradiction
  next nonempty =>
    have p : d.points ≠ [] := fun e => nonempty (List.isEmpty_iff.mpr e)
    obtain ⟨pict⟩ := Tiny.picture S faith metric
    have cap : q.vs.n < 2^k := by have := q.order;omega
    have result := q.solve S faith (fun x y => ⟨_,(metric x y).1⟩) room
    let f := fun x => q.toward (back x)
    let g (x : Live o v) i := q.read (Meter.read (array d.ports f).out i).out x
    have good (x i) (hi : i < d.ports.length) :
        g x i = d.weight δ Live.place x i := by
      unfold g
      rw [Names.lookup hi,Tiny.Data.weight,Tiny.Data.port_at hi]
      have e := (result (back d.ports[i])).1 x
      rw [left _ ((a.valid d m).support _ (List.getElem_mem hi))] at e
      exact e.agree (metric _ _)
    obtain ⟨ok,c,l⟩ := Tiny.Data.issue_spec bonus q.vs.ix p size left right a metric pict
      m cap good
    have y := array_work (xs:=d.ports) (f:=f) (fun x _ => (result (back x)).2)
    exact ⟨ok,Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans y
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.ports) _)) _) c,Nat.le_of_eq l⟩

end Diameter.Opening.Compact
