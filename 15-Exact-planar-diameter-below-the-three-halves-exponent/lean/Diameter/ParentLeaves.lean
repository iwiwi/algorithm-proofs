module

public import Diameter.ParentSearch

@[expose] public section

/-!
# Covering all pairs that remain in a parent

Build the map back to the parent once. Its codomain is empty only
when there are no sources to answer.
-/

namespace Diameter.Opening

open Planar.QCircuit

variable {X Y F : Type} {G : Layout X Y} {v : Patch G} {face : Y → F}
  {n h f k z t R N : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {xs ds : List (Tiny.Data o.Point)}

def within (v : Patch G) (x y : o.Point) := v.inside x.val ∧ v.inside y.val

structure LeafCover (v : Patch G) (xs ds : List (Tiny.Data o.Point)) (z t R : Nat) : Prop where
  present : ∀ d ∈ ds, d ∈ xs
  small : ∀ d ∈ ds, d.Size z t R
  inside : ∀ d ∈ ds, ∀ x ∈ d.points, v.inside x.val
  full : ∀ x : o.Point, v.inside x.val → ∃ d ∈ ds, x ∈ d.points

namespace Compact

variable (S : G.Sphere face n h f) (q : Compact v face n o k)
  (I : Index o.Point N) (bonus : Reward o.Point)

def leaves [Inhabited o.Point] (ds : List (Tiny.Data o.Point)) : Meter (Records o.Point) :=
  if h : 0 < q.vs.n then
    let t := Injection.inverse q.vs.ix I Live.place
    let back := fun x => (t.out x).getD (q.vs.ix.val ⟨0,h⟩)
    (Wide.gather ds (fun d => q.searchLeaf back bonus d)).add (t.work+4)
  else ⟨[],1⟩

noncomputable def leavesPrice (N z t R l : Nat) :=
  Injection.fee q.vs.n N k+4+(1+(3+q.searchLeafFee z t R+q.vs.n)*l)

include S in
theorem leaves_spec [Inhabited o.Point]
    (a : Tiny.World o.original xs) (metric : Realizes o.original δ) (faith : o.Exact)
    (room : v.p.h+Live.cap v < 2^k) (cap : N ≤ 2^k) (cover : LeafCover v xs ds z t R) :
    let w := q.leaves I bonus ds
    Records.Valid (score δ bonus) w.out (within v) ∧
      w.work ≤ q.leavesPrice N z t R ds.length ∧ w.out.length ≤ q.vs.n*ds.length := by
  dsimp only [leaves]
  split
  next h =>
    let e := Injection.inverse q.vs.ix I Live.place
    let back := fun x => (e.out x).getD (q.vs.ix.val ⟨0,h⟩)
    obtain ⟨ok,c⟩ := Injection.inverse_spec Live.one q.vs.ix I cap
    have right (x : Live o v) : back (Live.place x) = x := by
      dsimp only [back,e]
      rw [(ok _ x).mpr rfl];rfl
    have left (d) (m : d ∈ ds) (x) (p : x ∈ d.points) : Live.place (back x) = x := by
      obtain ⟨i,rfl⟩ := Live.full x (cover.inside d m x p)
      rw [right]
    let g := fun d => q.searchLeaf back bonus d
    have step := fun d m => q.searchLeaf_spec S bonus a metric faith room
      (cover.present d m) (cover.small d m) (left d m) right
    have r := Wide.records (xs:=ds) (f:=g) (r:=fun d => d.needs (Live.place (u:=v)))
      (fun d m => (step d m).1)
    obtain ⟨u,l⟩ := Wide.fee (f:=g) (fun d m => (step d m).2.1)
      (fun d m => (step d m).2.2)
    refine ⟨r.mono ?_,Nat.add_le_add (Nat.add_le_add_right c _) u,l⟩
    intro x y p
    obtain ⟨d,m,t⟩ := cover.full y p.2
    exact ⟨d,m,Live.full _ p.1,t⟩
  next empty =>
    refine ⟨Records.empty ?_,by dsimp only [leavesPrice];omega,Nat.zero_le _⟩
    intro x y l
    obtain ⟨i,_⟩ := Live.full x l.1
    exact empty (Nat.lt_of_le_of_lt (Nat.zero_le _) (q.vs.ix.key i).isLt)

end Compact
end Diameter.Opening
