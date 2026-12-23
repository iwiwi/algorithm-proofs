module

public import Diameter.Machine.ReadyTables
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Compiling a menu query at the point of use

The menu depends on the source. Specialization keeps its lookup cost
visible to the proof. The layer index is built outside the source
closure and shared by every query.
-/

namespace Diameter.Fan

open Multiple Polygon

variable {V D B F U : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f r k : Nat} {t : Strip D B m}

def menuIndex (S : A.Sphere face n h f) (tri : Triangulated A face out)
    (p : Proper t A face out) (I : Index B b) (w : D → Int) (E : Int)
    (row : Nat → B → Option Int) (cap : Fit n h f b m r k) (g : U → Layers.Menu) :
    Meter (U → Meter (List (Nat × Nat))) :=
  let J := p.sphere S I
  letI := Enumeration.equal J.faces
  letI := Enumeration.equal J.darts
  letI := Enumeration.equal J.vertices
  letI : Inhabited (Arc D B m) := ⟨.rim ⟨0,p.pos⟩⟩
  letI : Inhabited (Node V m) := ⟨.inr ⟨0,p.pos⟩⟩
  let q := Triangulated.collect J (p.inner S.toValid tri) cap.faces
  let L := p.listing S.toValid
  let z := Layers.prepare (t.map A) J.vertices J.darts (fun j => price A t w E (row j))
    L.first (Attach.select L) r k q.out.faces
  ⟨fun x => Layers.query (t.map A) J.vertices q.out.faces (.inl out) m inner z.out (g x),
    q.work+z.work+10⟩

realize_program_with menuIndex by intros; simp; omega

end Diameter.Fan

namespace Diameter.Opening.Panel

open Names

variable {X Y F U : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k R : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  (l : Panel r o p k) {c : Cuts l.sites.b m}

def tabulated (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
    (a : Cuts.Table c) (s : Sheets U m) (P H : Nat) (q : l.Ready m R) :
    Meter (U → Meter Pairs) :=
  let z := l.putRing c q.limit q.cap
  let t := Injection.inverse (Index.fin l.sites.b) (Index.fin l.rim.m) l.place.put
  let y := Fan.menuIndex (Gallery.sphere S r l.sectionAt)
    (triangulated S tri ok) z.out.ok (Index.fin l.rim.m) (r.edge o)
    (Fan.ringPrice l.sectionAt.vertices.n P H) (Fan.scene t.out a s H) q.space (Fan.menu c s H)
  ⟨y.out,z.work+t.work+y.work+12⟩

theorem tabulated_eq (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
    (a : Cuts.Table c) (s : Sheets U m) (P H : Nat) (q : l.Ready m R) :
    l.tabulated S tri ok a s P H q = l.diagrams S tri ok a s P H q := rfl

realize_program_with tabulated by intros; simp; omega
realize_as diagrams by tabulated using tabulated_eq

end Diameter.Opening.Panel

realize_program_with Decor.decideCut by
  intros
  simp
  omega

realize_program_with Carve.split by intros; simp; omega
realize_program_with Carve.divide by
  intro X Y G u b k
  cases b <;> simp [Meter.unit] <;> split
  all_goals first | simp <;> omega | split <;> simp <;> omega
realize_program_with Carve.step by
  intros
  split
  · simp [Meter.add]
  split <;> simp [Meter.add] <;> omega

realize_rec Carve.refineAt by
  intro X Y G r L k x u U
  cases x
  · simp [Safe]
  cases h : (Carve.step r L k u).out with
  | none => simp [Safe,h]
  | some p =>
    obtain ⟨v,w⟩ := p
    simp [Safe,h,reserve,Nat.mul_add]
    omega

realize_rec Carve.build by
  intro X Y G r L k x U
  pay_cases x

realize_rec Carve.materialize by
  intro X Y G L k x ys U
  pay_cases x
