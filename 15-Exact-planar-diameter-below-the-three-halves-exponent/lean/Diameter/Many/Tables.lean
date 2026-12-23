module

public import Diameter.Many.Cut

@[expose] public section

/-!
# Materializing the two distances for each selected vertex
-/

namespace Diameter.Many

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {X Y F : Type} {n h f : Nat} {A : Layout X Y} {face : Y → F}
    {G : Graph X} {w : Y → Int} {p : X → Int} {os : List X}
    (S : A.Sphere face n h f) (z : enough n) (sparse : h ≤ 6*n)

def one (w : Y → Int) (p : X → Int) (o : X) : Meter Layer :=
  let v := Hub.vectors S o w p
  let a := Hub.save S.vertices v.out.1
  let b := Hub.save S.vertices v.out.2
  ⟨(a.out,b.out),v.work+a.work+b.work+8⟩

def tables (w : Y → Int) (p : X → Int) (os : List X) : Meter (List Layer) :=
  let a := Meter.array os (one S w p)
  ⟨a.out.toList,a.work+2⟩

def compiled (S : A.Sphere face n h f) (w : Y → Int) (p : X → Int) (o : X) :=
  (one S w p o).out

theorem contents (w : Y → Int) (p : X → Int) (os : List X) :
    (tables S w p os).out = os.map (compiled S w p) := by
  simp [tables,compiled,Meter.array,Function.comp_def]

variable (e : Reduction A w G (universal n) n) (q : Feasible (network A w) p)
include z sparse e q

theorem one_spec (o : X) :
    Distances S.vertices G o (compiled S w p o) ∧
      Power (base n) (one S w p o).work (E+530) := by
  let v := Hub.vectors S o w p
  have r := Hub.vectors_spec S z sparse o e q
  refine ⟨?_,?_⟩
  · simp only [Distances,compiled,one,Hub.save,Slots.load]
    exact ⟨r.1,r.2.1⟩
  have c : Power (base n) v.work (E+510) := r.2.2
  have := upper z
  have g := (capacious z).toBase
  power_setup g
  apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Hub.save_cost S.vertices v.out.1) v.work)
    (Hub.save_cost S.vertices v.out.2)) 8)
  closed_cost

theorem tables_cost (l : smallSet n os.length) :
    Power (base n) (tables S w p os).work (E+44000) := by
  have := layers z l
  have c : Power (base n) (base n^(E+530)) (E+530) := Nat.le_refl _
  have g := (capacious z).toBase
  power_setup g
  apply Power.down _ (Nat.add_le_add_right (Meter.array_work (xs:=os)
    (f:=one S w p) (fun o _ => (one_spec S z sparse e q o).2.out)) 2)
  closed_cost

omit z sparse q in
theorem legal (l : X → Layer) (v : ∀ o, Distances S.vertices G o (l o)) :
    Valid S.vertices (Phase.size n) (os.map l) := by
  intro t m
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp m
  exact ⟨fun x => Hub.lengthBound S.vertices e ((v o).1 x),
    fun x => Hub.lengthBound S.vertices e ((v o).2 x)⟩

end Diameter.Many
