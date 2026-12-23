module

public import Diameter.Bands.Solver
public import Diameter.Machine.RunSigned
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

/-! The scale list is a sequence of triples preceding the standard input. -/

namespace Diameter.Bands

realize_program narrow
realize_program widen
realize_rec encode by
  intro ss x U
  cases ss <;> simp [Safe,reserve,Meter.add] <;> omega
realize_rec decode by
  intro ss x U
  cases ss <;> simp [Safe,reserve] <;> omega

end Diameter.Bands

namespace Diameter.Instance

realize_program_with narrowCost by intros; split <;> simp [Meter.add] <;> omega
realize_program rebuild
realize_program_with widenAll by pay_pass
realize_program_with solveBands by
  intros
  simp only
  split <;> simp [Meter.add] <;> omega

variable {n h f : Nat}

def parseBands (ss : Scales) (n h f W : Nat) (v : List (Fin n)) (r u : List (Fin h))
    (a : List (Fin f)) (w : List Int) (pv : v.length = h) (pr : r.length = h)
    (pu : u.length = h) (pa : a.length = h) (pw : w.length = h) :=
  let t := parse n h f W v r u a w pv pr pu pa pw
  (n,h,f,t.2.2.2.1,ss,())

realize_program parseBands

def triple (t : Int × Int × Int) :=
  Word.pair (.int t.1) (.pair (.int t.2.1) (.int t.2.2))

def bandInput (g : Instance n h f) (ss : Scales) :=
  Word.pair (.seq (ss.map triple)) g.input

def scaleShape := (Shape.int.prod (Shape.int.prod Shape.int)).list

theorem triples (ss : Scales) : scaleShape.atGrade 0 ss (.seq (ss.map triple)) :=
  Rows.atAll (R:=(Shape.int.prod (Shape.int.prod Shape.int)).atGrade 0)
    ss triple (fun _ => ⟨rfl,rfl,rfl⟩)

theorem parse_bands (g : Instance n h f) (ss : Scales) :
    Paid (Shape.nat.prod (Shape.nat.prod (Shape.nat.prod
      ((Instance.machineShape n h f).prod (scaleShape.prod Shape.unit)))))
      (n,h,f,g,ss,()) (parseBands.machineRate 0) parseBands.machineCode
      (g.bandInput ss) 0 emptyBill := by
  have p := parseBands.machinePaid ss n h f g.ceiling (List.ofFn g.map.vertex) (List.ofFn g.map.rev)
    (List.ofFn g.map.rot) (List.ofFn g.face) (List.ofFn g.cost) List.length_ofFn List.length_ofFn
    List.length_ofFn List.length_ofFn List.length_ofFn 0 (g.bandInput ss) (triples ss) rfl rfl rfl rfl
    (finColumn _) (finColumn _) (finColumn _) (finColumn _) (intColumn _)
  simp only [parseBands,parse,load_ofFn] at p
  exact p

end Diameter.Instance
