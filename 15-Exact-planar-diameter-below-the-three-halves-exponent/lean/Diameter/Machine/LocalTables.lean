module

public import Diameter.Machine.Contraction
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000


/-! Indexed searches and separator tables. -/

realize_program Diameter.Opening.Gallery.split
realize_program Diameter.Opening.locate
realize_program Diameter.Opening.Compact.toward
realize_program Diameter.Probe.applyEdits
realize_program_with Diameter.Envelope.Shared.existsIn by intros; simp; omega
realize_program Diameter.Envelope.Shared.ask
realize_program Diameter.Envelope.Slice.query
realize_program Diameter.Envelope.call
realize_program Diameter.Envelope.Choice.invoke
realize_program Diameter.Envelope.index
realize_program_with Diameter.Envelope.Shared.prepare by intros; simp; omega
realize_program Diameter.Cuts.Frame.Scene.classify
realize_program Diameter.Cuts.precedes
realize_program Diameter.Masks.clip
realize_program Diameter.Search.Memo.visit
realize_program Diameter.Opening.Compact.column
realize_program Diameter.Opening.Compact.direct
realize_program Diameter.Carve.children
realize_program Diameter.Carve.grid
realize_program Diameter.OrbitArray.names
realize_program Diameter.CycleRanks.build

/- Orbit proofs refer to a set of reachable darts. Its representation
carries no information. The generic execution lemma for naming works
for every representation of the orbit labels. -/
namespace Planar.QCircuit

def Moves.machineShape (D : Type) (f : D → D) (_ : Shape D) : Shape (Moves f) :=
  Shape.byValue (fun _ => Word.int 0)

def starts.machineCode := Code.lit 0
def starts.machineRate (_ : Nat) := 0

theorem starts.machinePaid {D : Type} (f : D → D) (d : D) (R : D → Word → Prop)
    (k : Nat) (s : Word)
    (_ : ((Shape.base R).arrow (fun _ => Shape.base R) (fun _ _ => 0)).atGrade k f (s.atPos 0))
    (_ : (Shape.base R).atGrade k d (s.atPos 1)) :
    Paid (Moves.machineShape D f (Shape.base R)) (starts f d)
      (starts.machineRate k) starts.machineCode s 0 emptyBill :=
  Paid.atom _ _ 0 _ rfl

end Planar.QCircuit

namespace Diameter.Assemble

open Planar.QPiece Planar.QFace OrbitArray

variable {X Y V D : Type} {n h k : Nat}

def materialized (G : Layout X Y) (A : Layout V D) (I : Index V n) (J : Index D h)
    (start : D) (ex : V → X) (ey : D → Y)
    (hot : D → Bool) (ok : Good A hot) (inc : Embedded G A ex ey hot)
    (cap : h ≤ 2^k) : Meter (Patch G) :=
  letI : Inhabited D := ⟨start⟩
  let a := names J A.next (cycles ok J) cap
  let c := a.out
  let inv := Enumeration.inverse J A.next
  let t := Slots.store c.faces.ix (fun x => Meter.unit (hot x.val))
  let tag := Slots.atKey c.faces.ix t.out
  have same (d : D) : tag (c.name d) = hot d := by
    unfold tag t
    rw [Slots.load]
    exact consistent ok c d
  let r : Dense.Views X Y V D _ := ⟨A,c.name,inv.out,start,tag,ex,ey⟩
  have g : Dense.Good G I J c.faces.ix r := by
    let S := sphere A I J c ok
    let r : A.Region c.name :=
      ⟨S.toValid,by obtain ⟨_,_,b,_⟩ := ok; exact b.loopless,fun x => tag x,by
        intro d off
        change ¬tag (c.name d) = true at off
        rw [same] at off
        obtain ⟨_,_,b,_,_,_,_,p⟩ := ok
        exact b.natural d (mt (p d).mpr off),
        inv.out,(Enumeration.inverse_spec J S.regions cap).1,none⟩
    let p : Piece := ⟨V,D,_,A,c.name,r,n,h,c.faces.n,S⟩
    exact ⟨p.vertices,p.faces,S.toValid,S.euler,r.loopless,r.natural,
      (Enumeration.inverse_spec J S.regions cap).1,inc.congr same⟩
  ⟨Dense.pack G I J c.faces.ix r g,a.work+inv.work+t.work+10⟩

theorem same_result (G : Layout X Y) (A : Layout V D) (I : Index V n) (J : Index D h)
    (start : D) (ex : V → X) (ey : D → Y)
    (hot : D → Bool) (ok : Good A hot) (inc : Embedded G A ex ey hot)
    (cap : h ≤ 2^k) :
    materialized G A I J start ex ey hot ok inc cap =
      equip G A I J start ex ey hot ok inc cap := rfl

realize_program_with materialized by intros; simp [Enumeration.inverse]; omega
realize_as equip by materialized using same_result

end Diameter.Assemble
