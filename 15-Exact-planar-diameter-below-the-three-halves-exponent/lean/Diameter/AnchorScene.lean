module

public import Diameter.ServeAnchor

@[expose] public section

namespace Diameter.Cuts.Frame

open Planar.QCircuit Names Meter Growth

structure Scene (X U : Type) {b m n : Nat} (c : Cuts b m) (d : Cuts b n) (N l : Nat) where
  a : Inputs X U c d
  I : Index X N
  p : Placement b l
  scale : Scale
  D : Nat
  rows : Sheets X m
  columns : Sheets U m

namespace Scene

variable {X U : Type} {b m n N l L R Y s : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l) (i : Fin m)

def classify := Cuts.classify e.I (e.rows i) (c.len i) e.D
def gaps := c.gaps i e.p e.scale.span e.scale.micro

def heavy (y : Targets X) (p : Gaps) : Heavy X U c d :=
  ⟨e.a.cuts,i,y,e.rows i,e.columns i,e.a.fine,p,e.scale⟩

structure Legal (e : Scene X U c d N l) (B : Book) (z : Sheets X n)
    (f : X → Fin b → Int) (w : U → Fin b → Int) (L R Y s : Nat) : Prop where
  data : e.a.OK B z f w L e.scale.names
  left : Full c f R e.rows
  right : Full c w R e.columns
  range : ∀ i x, (c.rise i f x).natAbs ≤ e.scale.extent
  big : Aligned e.p e.scale.macroWidth c
  fine : Aligned e.p s d
  steps : 0 < e.scale.steps
  width : e.scale.macroWidth = s*e.scale.steps
  pos : 0 < s
  short : s ≤ e.scale.span
  barrier : 0 < e.scale.barrier
  equal : e.scale.micro = s
  inner : 0 < e.scale.inner
  smooth : ∀ i x, Window.Smooth (row c f i) e.scale.cap (e.gaps i).out.short x
  nested : ∀ i x, Window.Smooth (row c f i) e.scale.innerCap (e.gaps i).out.near x
  positive : 0 < e.scale.names
  rows : N < 2^e.a.k
  reps : R ≤ 2^e.a.k
  bands : e.scale.bands ≤ 2^e.a.k
  count : R ≤ Y
  price : e.scale.names ≤ Y
  size : e.scale.macroWidth ≤ Y
  space : e.scale.bands ≤ Y
  options : e.scale.options ≤ Y

variable {e i} (a : e.Legal B z f w L R Y s)
include a

theorem Legal.t : 0 < e.scale.macroWidth := by rw [a.width];exact Nat.mul_pos a.pos a.steps

theorem Legal.len (i : Fin m) : c.len i ≤ e.scale.macroWidth := Cuts.width a.big a.t i

theorem Legal.partition (i : Fin m) :
    Partitioned e.a.cuts i (e.gaps i).out e.scale.macroWidth e.scale.span := by
  rw [gaps,a.equal]
  exact partitioned i e.a.cuts a.big a.fine a.t a.pos a.short

theorem Legal.subblocks (i : Fin m) (x : Nat) :
    (e.a.cuts.smallAt i x).val - (e.a.cuts.smallAt i 0).val < e.scale.steps := by
  have big := a.big
  rw [a.width] at big
  exact number big a.fine a.steps _ _ (e.a.cuts.ownsAt i 0).1 (e.a.cuts.ownsAt i x).1

theorem Legal.good {xs : List X} {y : Targets X} (sort : Listed c i f xs y)
    (heavy : ∀ x ∈ xs, (e.classify i).out x) :
    (e.heavy i y (e.gaps i).out).Good f w := by
  refine ⟨a.partition i,a.barrier,a.inner,a.positive,a.left.ok i,a.right.ok i,a.data.right,
    fun x _ => a.subblocks i x,a.smooth i,a.nested i,?_⟩
  intro j k le top
  change k < y.size at top
  have eq (j) (u : j < y.size) := heavy _ (sort.mem.mpr ⟨j,u,rfl⟩)
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Window.Ordered.self _ _ _
  exact sorted_heavy (a.left.ok i) e.I e.D (eq j (Nat.lt_trans lt top)) (eq k top)
    (sort.sorted _ _ lt top)

theorem Legal.stepFit : 0 < Y := Nat.lt_of_lt_of_le a.positive a.price

theorem Legal.limits (i : Fin m) :
    (e.rows i).count ≤ 2^e.a.k ∧ (e.columns i).count ≤ 2^e.a.k :=
  ⟨Nat.le_trans (a.left.bound i) a.reps,Nat.le_trans (a.right.bound i) a.reps⟩

end Scene
end Diameter.Cuts.Frame
