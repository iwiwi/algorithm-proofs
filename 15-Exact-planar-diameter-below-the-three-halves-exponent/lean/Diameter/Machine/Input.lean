module

public import Diameter.Machine.Records
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Flat data at the program entry

Five arrays of length h and four integers. The input contains no
functions or proof data. Columns are paired in binder order. The
program itself constructs the constant-time accessors.
-/

namespace Diameter.Instance

variable {n h f : Nat}

def load {X : Type} (xs : List X) (p : xs.length = h) (i : Fin h) :=
  xs[i.val]'(p.symm ▸ i.isLt)

def parse (n h f W : Nat) (v : List (Fin n)) (r u : List (Fin h))
    (a : List (Fin f)) (w : List Int) (pv : v.length = h) (pr : r.length = h)
    (pu : u.length = h) (pa : a.length = h) (pw : w.length = h) :=
  let g : Instance n h f := ⟨⟨load v pv,load r pr,load u pu⟩,load a pa,load w pw,W⟩
  (n,h,f,g,())

realize_program load
realize_program parse

theorem load_ofFn {X : Type} (g : Fin h → X) :
    load (List.ofFn g) List.length_ofFn = g := by
  funext i
  simp [load]

def input (g : Instance n h f) : Word :=
  .pair (.number n) (.pair (.number h) (.pair (.number f) (.pair (.number g.ceiling)
   (.pair (.seq ((List.ofFn g.map.vertex).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.map.rev).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.map.rot).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.face).map (fun x => .number x.val)))
   (.pair (.seq ((List.ofFn g.cost).map Word.int)) (.int 0)))))))))

theorem finColumn (xs : List (Fin n)) :
    (Shape.fin n).list.atGrade 0 xs (.seq (xs.map (fun x => Word.number x.val))) :=
  Rows.atAll (R:=(Shape.fin n).atGrade 0) xs (fun x => Word.number x.val) (fun _ => rfl)

theorem intColumn (xs : List Int) :
    Shape.int.list.atGrade 0 xs (.seq (xs.map Word.int)) :=
  Rows.atAll (R:=Shape.int.atGrade 0) xs Word.int (fun _ => rfl)

theorem parse_input (g : Instance n h f) :
    Paid (Shape.nat.prod (Shape.nat.prod (Shape.nat.prod ((Instance.machineShape n h f).prod Shape.unit))))
      (n,h,f,g,()) (parse.machineRate 0) parse.machineCode g.input 0 emptyBill := by
  have p := parse.machinePaid n h f g.ceiling (List.ofFn g.map.vertex) (List.ofFn g.map.rev)
    (List.ofFn g.map.rot) (List.ofFn g.face) (List.ofFn g.cost) List.length_ofFn List.length_ofFn
    List.length_ofFn List.length_ofFn List.length_ofFn 0 g.input rfl rfl rfl rfl
    (finColumn _) (finColumn _) (finColumn _) (finColumn _) (intColumn _)
  simp only [parse,load_ofFn] at p
  exact p

end Diameter.Instance
