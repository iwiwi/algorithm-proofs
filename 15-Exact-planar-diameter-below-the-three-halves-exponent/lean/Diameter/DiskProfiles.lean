module

public import Diameter.RopeNames
public import Diameter.RimRadius
public import Diameter.FiniteRange
public import Diameter.FirstExit
public import Diameter.Aligned

@[expose] public section

/-!
# Both profile bounds on the same nonempty bins
-/

namespace Diameter

open Planar.QCircuit Multiple Names

def profiles (w W : Nat) := (w*Profiles.length (6*w*w*W)+1)^3

variable {X Y F U : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k W w a : Nat} {o : Origin G}

theorem Origin.padded (ok : o.Exact) {x y : o.Point} {b : Int}
    (q : Shortest o.original x y b) : Shortest (network G o.w) x.val y.val b := by
  refine ⟨o.to_padded q.1,?_⟩
  intro d p
  obtain ⟨_,v,l⟩ := ok _ _ _ p
  exact Int.le_trans (q.2 _ v) l

namespace Opening.Panel

variable {r : Gallery u face n} {p : u.p.F} {H : X → Nat}
  (S : G.Sphere face n h f) (grade : Graded o W H)
  (l : Panel r o p k) {c : Cuts l.sites.b m} (align : Cuts.Aligned l.place w c)
  (pos : 0 < w)

def atPort (x : Fin l.sites.b) := node r.parts.ok (l.sites.ix.val x)
def source (x : Fin l.sites.b) := endpoint (l.sites.ix.val x)
def rows (y : U → r.V p) (x : U) := l.dist (y x)

include S grade

theorem sameGap (faith : o.Exact) (x y : Fin l.sites.b)
    (h₁ : (l.place.put y).val - (l.place.put x).val ≤ w)
    (h₂ : (l.place.put x).val - (l.place.put y).val ≤ w) :
    Near (r.graph o p) W (l.atPort x) (l.atPort y) (6*w*w) ∧
    Near o.original W (l.source x) (l.source y) (6*w*w) := by
  have one (i j : Fin l.sites.b) (le : (l.place.put i).val ≤ (l.place.put j).val)
      (bound : (l.place.put j).val - (l.place.put i).val ≤ w) :
      Near (r.graph o p) W (l.atPort i) (l.atPort j) (6*w*w) ∧
      Near o.original W (l.source i) (l.source j) (6*w*w) := by
    have u := Nat.mul_le_mul (Nat.mul_le_mul_left 6 bound) bound
    exact ⟨(disk_near S.toValid r grade l.rim _ _ le).more u,
      (global_near S.toValid r grade faith l.rim _ _ le).more u⟩
  rcases Nat.le_total (l.place.put x).val (l.place.put y).val with e|e
  · exact one _ _ e h₁
  obtain ⟨d,g⟩ := one _ _ e h₂
  exact ⟨d.symm,g.symm⟩

include align pos

theorem localCount (faith : o.Exact) (y : U → r.V p) (i : Fin m) :
    Counts (row c (l.rows y) i) (c.len i) (profiles w W) := by
  have T := Gallery.sphere S r l.sectionAt
  obtain ⟨δ,v⟩ := (reachable T.toValid (r.edge o)).matrix (by
    rintro _ _ _ ⟨d,_,_,rfl⟩; exact positive o.pos d.val)
  refine profileCount T v.rev ((drawn T.toValid _).rev T.toValid) y l.atPort
    (Cuts.width align pos) (fun x j => (l.shortest _ _).agree (v _ _)) ?_ i
  intro _ x z a b
  obtain ⟨_,p,h⟩ := (l.sameGap S grade faith x z
    (Nat.le_of_lt (Cuts.nearby align pos a b))
    (Nat.le_of_lt (Cuts.nearby align pos b a))).1.2
  exact ⟨_,p.rev,h⟩

theorem globalCount (faith : o.Exact) (y : U → o.Point) {d : U → Fin l.sites.b → Int}
    (real : ∀ x j, Shortest o.original (y x) (l.source j) (d x j)) (i : Fin m) :
    Counts (row c d i) (c.len i) (profiles w W) := by
  obtain ⟨δ,v⟩ := (reachable S.toValid o.w).matrix (by
    rintro _ _ _ ⟨j,_,_,rfl⟩; exact o.pos j)
  refine profileCount S v (drawn S.toValid _) (fun x => (y x).val)
    (fun j => (l.source j).val) (Cuts.width align pos)
    (fun x j => (Origin.padded faith (real x j)).agree (v _ _)) ?_ i
  intro _ x z a b
  obtain ⟨_,e,h⟩ := (l.sameGap S grade faith x z
    (Nat.le_of_lt (Cuts.nearby align pos a b))
    (Nat.le_of_lt (Cuts.nearby align pos b a))).2.1
  exact ⟨_,o.to_padded e,h⟩

omit S grade align pos in
theorem stored {B : Book} {v : r.V p → Rope} (st : l.Local B v) {y : U → r.V p}
    (real : ∀ x, r.genuine o (y x)) : Stored B k (v ∘ y) (l.rows y) :=
  ⟨st.sound,fun _ => st.ok _,st.room,fun x => st.left _ (real x),fun x => st.right _ (real x)⟩

def localNames (I : Index U a) (c : Cuts l.sites.b m) (v : U → Rope) :=
  combine I c (ropeInput v k c)

theorem localNames_spec (faith : o.Exact) (I : Index U a) (cap : a < 2^k)
    {B : Book} {v : U → Rope} {y : U → r.V p} (st : Stored B k v (l.rows y)) :
    let z := l.localNames I c v
    Full c (l.rows y) (profiles w W) z.out ∧
    z.work ≤ totalFee a m w (cmpRate l.sites.b k) (5+k) (profiles w W) k :=
  combine_spec cap (Cuts.width align pos) (ropeValid st I)
    (l.localCount S grade align pos faith y)

end Opening.Panel
end Diameter
