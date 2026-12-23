module

public import Diameter.Near.Local

@[expose] public section

/-!
# Sharing the port searches for a whole tiny patch
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter

open Analysis Opening Carve
variable {X Y F : Type} {G : Layout X Y} {v : Patch G} {face : Y → F}
  {B n h f k z t R N W M L : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {ht : X → Nat} {xs ds : List (Tiny.Data o.Point)} {g : Layer G}

variable [Inhabited o.Point] (S : G.Sphere face n h f)
  (q : Compact v face n o k) (back : o.Point → Live o v) (d : Tiny.Data o.Point)

def solveChild :=
  let a := array d.ports (fun x => q.toward (back x))
  (entries d (fun x i => q.read (Meter.read a.out i).out (back x))).add (a.work+4)

noncomputable def childFee (v : Patch G) (k z t : Nat) :=
  1+(Seeded.cost v.p.h (Live.cap v) k+3)*t+4+entriesFee z t

variable {d back}

include S in
theorem solveChild_spec (a : Tiny.World o.original xs) (metric : Realizes o.original δ)
    (faith : o.Exact) (room : v.p.h+Live.cap v < 2^k) (m : d ∈ xs) (size : d.Size z t R)
    (left : ∀ x ∈ d.points, Live.place (back x) = x) :
    let u := solveChild q back d
    Complete δ u.out (fun x y => x ∈ d.points ∧ y ∈ d.points) ∧
      u.work ≤ childFee v k z t ∧ u.out.length ≤ z*z := by
  have result := q.solve S faith (fun x y => ⟨_,(metric x y).1⟩) room
  let f := fun x => q.toward (back x)
  let g (x : o.Point) i := q.read (Meter.read (array d.ports f).out i).out (back x)
  have good (x) (l : x ∈ d.points) (i) (hi : i < d.ports.length) :
      g x i = δ x (d.port i) := by
    unfold g
    rw [Names.lookup hi,Tiny.Data.port_at hi]
    have e := (result (back d.ports[i])).1 (back x)
    rw [left _ ((a.valid d m).support _ (List.getElem_mem hi)),left x l] at e
    exact e.agree (metric _ _)
  obtain ⟨u,c,l⟩ := entries_spec a metric m size good
  have y := array_work (xs:=d.ports) (f:=f) (fun x _ => (result (back x)).2)
  exact ⟨u,Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans y
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.ports) _)) _) c,l⟩

variable (I : Index o.Point N)

def table (ds : List (Tiny.Data o.Point)) : Meter (Answers o.Point) :=
  if h : 0 < q.vs.n then
    let t := Injection.inverse q.vs.ix I Live.place
    let back := fun x => (t.out x).getD (q.vs.ix.val ⟨0,h⟩)
    (Wide.gather ds (solveChild q back)).add (t.work+4)
  else ⟨[],1⟩

def together (ds : List (Tiny.Data o.Point)) (x y : o.Point) :=
  ∃ d ∈ ds, x ∈ d.points ∧ y ∈ d.points

include S in
theorem table_spec (a : Tiny.World o.original xs) (metric : Realizes o.original δ)
    (faith : o.Exact) (room : v.p.h+Live.cap v < 2^k) (cap : N ≤ 2^k)
    (cover : LeafCover v xs ds z t R) :
    let w := table q I ds
    Complete δ w.out (together ds) ∧
      expense w ≤ Injection.fee q.vs.n N k+4+1+(3+childFee v k z t+z*z+z*z)*ds.length := by
  dsimp only [table]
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
    let g := solveChild q back
    have step := fun d m => solveChild_spec S q a metric faith room
      (cover.present d m) (cover.small d m) (left d m)
    have r := union (l:=ds) (f:=g) (p:=fun d x y => x ∈ d.points ∧ y ∈ d.points)
      (r:=together ds) (fun _ m => (step _ m).1) (fun _ _ t => t)
    obtain ⟨u,l⟩ := Wide.fee (f:=g) (fun _ m => (step _ m).2.1)
      (fun _ m => (step _ m).2.2)
    refine ⟨r,?_⟩
    rw [expense_add,Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right c 4) (Nat.add_le_add u l))
      (by omega)
  next empty =>
    refine ⟨⟨fun _ m => by contradiction,?_⟩,by simp [expense];omega⟩
    rintro x y ⟨d,m,l,_⟩
    obtain ⟨i,_⟩ := Live.full x (cover.inside _ m _ l)
    exact (empty (Nat.lt_of_le_of_lt (Nat.zero_le _) (q.vs.ix.key i).isLt)).elim

end Diameter.Near
