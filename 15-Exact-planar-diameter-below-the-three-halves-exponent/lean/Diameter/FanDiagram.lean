module

public import Diameter.StripMinimum

@[expose] public section

/-!
# Diagrams from priced boundary occurrences

Only the strip and the disk, including their compact enumerations,
are needed to run the shared construction.
-/

namespace Diameter.Fan

open Planar.QCircuit Multiple Polygon

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f P r k : Nat} {t : Strip D B m} {E : Int} {w : D → Int} {v : B → Option Int}
  {row : Nat → B → Option Int} {menu : Layers.Menu}

structure Fit (n h f b m r k : Nat) : Prop where
  vertices : n+m+m ≤ 2^k
  darts : h+(b+b+(m+m+(m+m)))+m*2 < 2^k
  faces : f+(b+m) ≤ 2^k
  height : r*m ≤ 2^k

structure Matches (t : Strip D B m) (r : Nat) (row : Nat → B → Option Int)
    (menu : Layers.Menu) (v : B → Option Int) : Prop where
  width : ∀ i, i < m → (menu i).1 < r
  move : ∀ x, let q := menu (t.owner x).val
    v x = (row q.1 x).map (·+q.2)

variable (S : A.Sphere face n h f) (tri : Triangulated A face out)
  (p : Proper t A face out) (I : Index B b)

abbrev Triangles (A : Layout V D) (t : Strip D B m) (face : D → F) (out : F) :=
  Triangulated.Bounded (t.map A) (t.label face out) (.inl out)

def disk (S : A.Sphere face n h f) (p : Proper t A face out) (I : Index B b)
    (q : Triangles A t face out)
    (u : Layers.Safe (t.map A) m (site m p.pos) inner (entry m p.pos) E (price A t w E v))
    {δ : Node V m → Node V m → Int} (dist : Realizes (net A t w E v) δ) :
    Disk (Node V m) (Arc D B m) (Tile F B m) where
  A := t.map A
  face := t.label face out
  out := .inl out
  G := net A t w E v
  δ := δ
  site := site m p.pos
  n := n+m
  h := h+(b+b+(m+m+(m+m)))
  f := f+(b+m)
  m := m
  S := p.sphere S I
  dist := dist
  draw := drawn (p.sphere S I).toValid _
  L := p.listing S.toValid
  sites _ _ := rfl
  inside := q.triangle
  entry := entry m p.pos
  border d h := by
    obtain ⟨i,rfl⟩ := (p.rim_iff _).mp h
    have eq : point p.pos (step i).val = step i := Fin.ext (point_ok _ _ (step i).isLt)
    exact ⟨_,(step i).isLt,by rw [entry,eq,prior_step]⟩
  arc i hi := ⟨rfl,congrArg Sum.inr (previous p.pos i hi),congrArg Sum.inr (step_prior _)⟩
  E := E
  pos := u.pos
  metric _ _ a b := (dist _ _).agree (u.metric a b)

abbrev Answers := Layers.Menu → Meter (List (Nat × Nat))

def build (S : A.Sphere face n h f) (tri : Triangulated A face out)
    (p : Proper t A face out) (I : Index B b) (w : D → Int) (E : Int)
    (row : Nat → B → Option Int) (cap : Fit n h f b m r k) : Meter Answers :=
  let U := p.sphere S I
  letI := Enumeration.equal U.faces
  letI := Enumeration.equal U.darts
  letI := Enumeration.equal U.vertices
  letI : Inhabited (Arc D B m) := ⟨.rim ⟨0,p.pos⟩⟩
  letI : Inhabited (Node V m) := ⟨.inr ⟨0,p.pos⟩⟩
  let q := Triangulated.collect U (p.inner S.toValid tri) cap.faces
  let L := p.listing S.toValid
  let z := Layers.prepare (t.map A) U.vertices U.darts (fun j => price A t w E (row j))
    L.first (Attach.select L) r k q.out.faces
  ⟨Layers.query (t.map A) U.vertices q.out.faces (.inl out) m inner z.out,q.work+z.work+10⟩

def cost (n h f b m r k : Nat) :=
  Separator.sampleFee (h+(b+b+(m+m+(m+m)))) (f+(b+m)) k+4*(f+(b+m))+5+
    Layers.cost (n+m) (h+(b+b+(m+m+(m+m)))) (f+(b+m)) m r k+10

def queryCost (m k : Nat) := diagramCost m k k k (Layers.fee k)

structure Right (A : Layout V D) (t : Strip D B m) (pos : 0 < m)
    (w : D → Int) (v : B → Option Int) (E : Int) (δ : Node V m → Node V m → Int)
    (C : Cells δ (site m pos) (· < m)) (es : List (Nat × Nat)) : Prop where
  metric : Realizes (net A t w E v) δ
  active : ∀ i, i < m → C.color (site m pos i) = i
  scores : ∀ i, i < m → ∀ x, Score A t w v (point pos i) x (δ (site m pos i) (.inl x))
  links : ∀ i j, (i,j) ∈ es ↔ i < j ∧ C.Neighbor (t.map A) i j
  sparse : es.length ≤ 2*m

theorem spec (cap : Fit n h f b m r k) (lo : ∀ d, 0 ≤ w d) (hi : ∀ d, w d ≤ (P : Int))
    (a : Cheap t n P E v) (good : ∀ j, j < r → Cheap t n P E (row j))
    (mat : Matches t r row menu v) :
    let z := build S tri p I w E row cap
    let y := z.out menu
    z.work ≤ cost n h f b m r k ∧ y.work ≤ queryCost m k ∧
      ∃ δ C, Right A t p.pos w v E δ C y.out := by
  let U := p.sphere S I
  letI := Enumeration.equal U.faces
  letI := Enumeration.equal U.darts
  letI := Enumeration.equal U.vertices
  letI : Inhabited (Arc D B m) := ⟨.rim ⟨0,p.pos⟩⟩
  letI : Inhabited (Node V m) := ⟨.inr ⟨0,p.pos⟩⟩
  let q := Triangulated.collect U (p.inner S.toValid tri) cap.faces
  have u := safe p S.toValid S.vertices lo hi a
  obtain ⟨δ,dist⟩ := (reachable U.toValid (price A t w E v)).matrix
    (by rintro _ _ _ ⟨d,_,_,rfl⟩;exact u.nonneg d)
  let X := disk S p I q.out u dist
  have room : Layers.Space X r k := ⟨p.pos,cap.vertices,cap.darts,cap.faces,cap.height⟩
  have panels : Trees.Fits X q.out.faces := ⟨q.out.distinct,q.out.all,q.out.triple⟩
  have mix : Layers.Mix X inner (price A t w E v) r (fun j => price A t w E (row j)) menu := by
    refine ⟨rfl,u,fun j hj => safe p S.toValid S.vertices lo hi (good j hj),mat.width,?_⟩
    intro i z
    apply shift a.pos
    intro x eq
    have e := mat.move x
    dsimp only at e
    rw [eq,point_ok p.pos _ z] at e
    exact e
  obtain ⟨bill,links,count,c⟩ := Layers.spec room panels mix
  have l : Live m (Disk.all m) := ⟨fun _ a => a,0,p.pos⟩
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Triangulated.bill U _ cap.faces) bill) _,
    c,δ,cells X.δ X.site l,dist,fun _ h => X.owns l h,fun i z _ => score p u i z (dist _ _),?_,count⟩
  intro i j
  exact (links i j).trans ⟨fun h => ⟨h.2.1,Nat.ne_of_lt h.2.1,h.2.2⟩,
    fun h => ⟨l,h.1,h.2.2⟩⟩

end Diameter.Fan
