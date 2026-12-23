module

public import Diameter.Machine.Records
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Resetting the numbering at a separator

Children have different vertex, dart and face types. The semantic
algorithm uses subtypes and retains the indexing functions. During
execution we materialize all the columns of a child once, translating
the internal values to its **own** three dense numberings. All future
lookups in that child have a bound independent of recursion depth.
-/

namespace Diameter.Machine.Dense

open Planar.QPiece

structure Column (X : Type) where
  fallback : X
  table : Array X

variable {X Y V D F : Type} {n h f : Nat}

def write (I : Index V n) (x : V) (g : V → X) : Meter (Column X) :=
  ⟨⟨g x,(I.list.map g).toArray⟩,n⟩

def read (I : Index V n) (c : Column X) (x : V) :=
  c.table[(I.key x).val]?.getD c.fallback

@[simp] theorem recover (I : Index V n) (y : V) (g : V → X) :
    read I (write I y g).out = g := by
  funext x
  simp [read,write,Index.list,I.left]

realize_record Column
realize_program_with write by intros; simp [Index.length]
realize_program read

structure Views (X Y V D F : Type) where
  incidences : Layout V D
  face : D → F
  prev : D → D
  start : D
  tag : F → Bool
  vertex : V → X
  dart : D → Y

structure Columns (X Y : Type) (n h f : Nat) where
  head : Column (Fin n)
  rev : Column (Fin h)
  rot : Column (Fin h)
  face : Column (Fin f)
  prev : Column (Fin h)
  start : Fin h
  tag : Column Bool
  vertex : Column X
  dart : Column Y

realize_record Views
realize_record Columns

def cells (I : Index V n) (J : Index D h) (K : Index F f) (r : Views X Y V D F) :=
  let A := r.incidences
  let d := r.start
  let atD := A.vertex d
  (⟨(write J d (I.key ∘ A.vertex)).out,
    (write J d (J.key ∘ A.rev)).out,
    (write J d (J.key ∘ A.rot)).out,
    (write J d (K.key ∘ r.face)).out,
    (write J d (J.key ∘ r.prev)).out,
    J.key d,
    (write K (r.face d) r.tag).out,
    (write I atD r.vertex).out,
    (write J d r.dart).out⟩ : Columns X Y n h f)

def readCol (I : Index V n) (J : Index D h) (c : Column (Fin h)) :=
  fun x => J.val (read I c x)

@[simp] theorem read_key (I : Index V n) (J : Index D h) (x : V) (g : V → D) :
    readCol I J (write I x (J.key ∘ g)).out = g := by
  funext y
  simp [readCol,J.left]

def restore (I : Index V n) (J : Index D h) (K : Index F f) (c : Columns X Y n h f) :
    Views X Y V D F :=
  ⟨⟨readCol J I c.head,readCol J J c.rev,readCol J J c.rot⟩,
   readCol J K c.face,readCol J J c.prev,J.val c.start,read K c.tag,
   read I c.vertex,read J c.dart⟩

theorem restore_cells (I : Index V n) (J : Index D h) (K : Index F f) (r : Views X Y V D F) :
    restore I J K (cells I J K r) = r := by
  simp [restore,cells,J.left]

realize_program cells
realize_program readCol
realize_program restore

def prepare (_G : Layout X Y) (I : Index V n) (J : Index D h) (K : Index F f)
    (r : Views X Y V D F) (_vn : n ≤ h) (_ff : f ≤ h) :=
  (⟨(n,h,f,cells I J K r,()),h⟩ : Meter _)

realize_program_with prepare by intros; simp [write]; omega

def numberInputs (n h f : Nat) (c : Columns X Y n h f) :=
  (n,h,f,c,Index.fin n,Index.fin h,Index.fin f,())

realize_program numberInputs

def fields (I : Index V n) (J : Index D h) (K : Index F f) (r : Views X Y V D F) :=
  ((r.incidences,r.face,(r.prev,(none : Option (D → Nat)),()),n,h,f,(I,J,K,()),()),
    (r.start,r.tag,()),r.vertex,r.dart,())

def openColumns (n h f : Nat) (c : Columns X Y n h f)
    (I : Index V n) (J : Index D h) (K : Index F f) :=
  fields I J K (restore I J K c)

realize_program fields
realize_program openColumns

end Diameter.Machine.Dense

namespace Diameter.Machine.Dense

variable {V D F X Y : Type} {n h f : Nat}

theorem indexWord (I : Index V n) {k : Nat} {v : Word}
    (a : (Index.machineShape (Fin n) n (Shape.fin n)).atGrade k (Index.fin n) v) :
    (Index.machineShape V n (Shape.numbered I)).atGrade k I v := by
  refine ⟨fun x y u => a.1 (I.key x) y u,fun i w b => ?_,trivial⟩
  have t := a.2.1 i w b
  apply t.change _ (Nat.le_refl _)
  intro p eq
  change p = Word.number (I.key (I.val i)).val
  rw [I.right]
  exact eq

structure Good (G : Layout X Y) (I : Index V n) (J : Index D h) (K : Index F f)
    (r : Views X Y V D F) : Prop where
  vn : n ≤ h
  ff : f ≤ h
  valid : r.incidences.Valid r.face
  euler : 2*(n+f) = h+4
  loopless : r.incidences.Loopless
  natural : ∀ d, ¬r.tag (r.face d) → r.incidences.next (r.incidences.next (r.incidences.next d)) = d
  inv : Inverse r.incidences.next r.prev
  subset : Embedded G r.incidences r.vertex r.dart (fun d => r.tag (r.face d))

def pack (G : Layout X Y) (I : Index V n) (J : Index D h) (K : Index F f)
    (r : Views X Y V D F) (g : Good G I J K r) : Patch G :=
  let S : r.incidences.Sphere r.face n h f := ⟨g.valid,I,J,K,g.euler⟩
  let region : r.incidences.Region r.face :=
    ⟨g.valid,g.loopless,fun x => r.tag x,g.natural,r.prev,g.inv,none⟩
  let piece : Planar.QPiece.Piece :=
    ⟨V,D,F,r.incidences,r.face,region,n,h,f,S⟩
  ⟨piece,⟨r.start,r.tag,fun _ => Iff.rfl⟩,r.vertex,r.dart,g.subset⟩

def budget := openColumns.machineRate (numberInputs.machineRate 0)

end Diameter.Machine.Dense

def Diameter.Patch.stableShape {X Y : Type} (G : Layout X Y) (A : Shape X) (B : Shape Y) :=
  (Patch.machineShape G A B).frozen Dense.budget


namespace Diameter.Machine.Dense

variable {V D F X Y : Type} {n h f : Nat}

def pack.machineRate (k : Nat) := plus (prepare.machineRate k) (plus (numberInputs.machineRate 0) budget)
def pack.machineCode :=
  Code.enter prepare.machineCode (.enter numberInputs.machineCode openColumns.machineCode)

set_option maxRecDepth 4096 in
theorem pack.machinePaid
    (G : Layout X Y) (I : Index V n) (J : Index D h) (K : Index F f)
    (r : Views X Y V D F) (g : Good G I J K r)
    (U : V → Word → Prop) (T : D → Word → Prop) (Z : F → Word → Prop)
    (R : X → Word → Prop) (S : Y → Word → Prop) (k : Nat) (s : Word)
    (hn : Shape.nat.atGrade k n (s.atPos 0)) (hh : Shape.nat.atGrade k h (s.atPos 1))
    (hf : Shape.nat.atGrade k f (s.atPos 2))
    (a : (Layout.machineShape X Y (Shape.base R) (Shape.base S)).atGrade k G (s.atPos 3))
    (b : (Index.machineShape V n (Shape.base U)).atGrade k I (s.atPos 4))
    (c : (Index.machineShape D h (Shape.base T)).atGrade k J (s.atPos 5))
    (d : (Index.machineShape F f (Shape.base Z)).atGrade k K (s.atPos 6))
    (e : (Views.machineShape X Y V D F (Shape.base R) (Shape.base S) (Shape.base U)
        (Shape.base T) (Shape.base Z)).atGrade k r (s.atPos 7)) :
    Paid (Patch.stableShape G (Shape.base R) (Shape.base S)) (pack G I J K r g)
      (pack.machineRate k) pack.machineCode s h emptyBill := by
  have prep := prepare.machinePaid G I J K r g.vn g.ff R S U T Z k s hn hh hf a b c d e
  have both := prep.enter (Patch.stableShape G (Shape.base R) (Shape.base S)) (pack G I J K r g)
    (l:=plus (numberInputs.machineRate 0) budget) (r:=0) (e:=emptyBill)
    (u:=.enter numberInputs.machineCode openColumns.machineCode) (by
      intro v hv
      have inp := numberInputs.machinePaid n h f (cells I J K r) R S 0 v
        hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
      refine inp.enter (l:=budget) (u:=openColumns.machineCode) (r:=0) (e:=emptyBill) _ _ ?_
      intro w hw
      have load := openColumns.machinePaid n h f (cells I J K r) I J K R S
        ((Shape.numbered I).atGrade 0) ((Shape.numbered J).atGrade 0)
        ((Shape.numbered K).atGrade 0) (numberInputs.machineRate 0) w
        hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 (indexWord I hw.2.2.2.2.1)
        (indexWord J hw.2.2.2.2.2.1) (indexWord K hw.2.2.2.2.2.2.1)
      rw [openColumns,restore_cells] at load
      exact load.retag _ _ (fun _ hv => hv))
  rw [Nat.max_zero] at both
  exact both

end Diameter.Machine.Dense

realize_record Diameter.Carve.Group
