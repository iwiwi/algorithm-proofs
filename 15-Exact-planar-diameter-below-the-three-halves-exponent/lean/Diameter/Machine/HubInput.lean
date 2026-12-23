module

public import Diameter.Machine.Many
public import Diameter.Hub.Driver
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 420000

/-!
# An additional dart column in the input
-/

namespace Diameter.Instance

realize_program core
realize_program_with hubLarge by intros; simp
realize_program_with hubPart by
  intros
  split <;> simp
realize_program_with solveHub by
  intros
  split
  · simp only
    split <;> simp [Meter.add] <;> omega
  simp

variable {n h f : Nat}

def parseHub (n : Nat) (os : List (Fin n)) (c : List Int) (h f W : Nat) (v : List (Fin n)) (r u : List (Fin h))
    (a : List (Fin f)) (w : List Int) (pv : v.length = h) (pr : r.length = h)
    (pu : u.length = h) (pa : a.length = h) (pw : w.length = h)
    (pc : c.length = h) :=
  let t := parse n h f W v r u a w pv pr pu pa pw
  (n,h,f,t.2.2.2.1,os,load c pc,())

realize_program parseHub

/-- The vertex count is followed by the selected vertices, the core
cost column and the remaining fields of the ordinary input. -/
def hubInput (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int) :=
  Word.pair (.number n) (.pair (.seq (os.map fun x => Word.number x.val))
    (.pair (.seq ((List.ofFn w).map Word.int)) g.input.right))

def hubShape (h : Nat) := (Shape.fin h).arrow (fun _ => Shape.int) (fun _ _ => 0)

theorem parse_hub (g : Instance n h f) (os : List (Fin n)) (w : Fin h → Int) :
    Paid (Shape.nat.prod (Shape.nat.prod (Shape.nat.prod
      ((Instance.machineShape n h f).prod ((Shape.fin n).list.prod ((hubShape h).prod Shape.unit))))))
      (n,h,f,g,os,w,()) (parseHub.machineRate 0) parseHub.machineCode
      (g.hubInput os w) 0 emptyBill := by
  have p := parseHub.machinePaid n os (List.ofFn w) h f g.ceiling (List.ofFn g.map.vertex)
    (List.ofFn g.map.rev) (List.ofFn g.map.rot) (List.ofFn g.face) (List.ofFn g.cost)
    List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn List.length_ofFn
    List.length_ofFn 0 (g.hubInput os w) rfl (finColumn _) (intColumn _) rfl rfl rfl
    (finColumn _) (finColumn _) (finColumn _) (finColumn _) (intColumn _)
  simp only [parseHub,parse,load_ofFn] at p
  exact p

end Diameter.Instance
