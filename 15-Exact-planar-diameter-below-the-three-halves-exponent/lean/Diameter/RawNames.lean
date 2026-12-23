module

public import Diameter.PrepareDisk

@[expose] public section

/-!
# Explicit row inputs

Used for one-column blocks, short vectors at leaves, and slices of a
representative. Each comparison pays for reading both vectors.
-/

namespace Diameter.Names

open Planar.QCircuit Envelope Meter

variable {X Y : Type} {m n d e h : Nat}
  {f : X → Nat → Int} {g : Y → Nat → Int}

theorem lex_same {a b : X} {x y : Y}
    (p : ∀ i, i < m → f a i = g x i) (q : ∀ i, i < m → f b i = g y i) :
    Lex f m 0 a b ↔ Lex g m 0 x y := by
  constructor
  · intro le j u k t
    rw [←p j k,←q j k]
    apply le _ u k
    intro i l s
    rw [p i (by omega),q i (by omega),t i l s]
  intro le j u k t
  rw [p j k,q j k]
  apply le _ u k
  intro i l s
  rw [←p i (by omega),←q i (by omega),t i l s]

def plainRow (r : X → Nat → Meter Int) (m : Nat) (x : X) : Meter Numeric.Row :=
  let u := r x 0
  let t := tabulate m fun j => let z := r x j; ⟨z.out-u.out,z.work+1⟩
  ⟨⟨0,t.out⟩,u.work+t.work+2⟩

def plain (r : X → Nat → Meter Int) (m : Nat) : Input X where
  get := r
  cmp x y :=
    let a := plainRow r m x
    let b := plainRow r m y
    (Numeric.le a.out b.out 0 m).add (a.work+b.work+2)

def plainCost (m e : Nat) := perRep m e+perRep m e+2+(1+4*m)

variable {r : X → Nat → Meter Int} (ok : ∀ x i, i < m → (r x i).out = f x i ∧ (r x i).work ≤ e)
  (pos : 0 < m)
include ok pos

theorem plainRow_spec (x : X) :
    (∀ j, j < m → Numeric.data (plainRow r m x).out j = delta f x j) ∧
      (plainRow r m x).work ≤ perRep m e := by
  constructor
  · intro i hi
    simp only [plainRow,Numeric.data,tabulate_read hi,delta,(ok x i hi).1,(ok x 0 pos).1]
  exact Nat.add_le_add_right (Nat.add_le_add (ok _ 0 pos).2
    (tabulate_work (g:=fun i => ⟨(r x i).out-(r x 0).out,(r x i).work+1⟩)
      (fun i s => Nat.add_le_add_right (ok _ i s).2 _))) _

theorem plain_spec (I : Index X n) (width : m ≤ h) :
    Valid (plain r m) I m f (plainCost h e) e := by
  refine ⟨⟨fun _ _ _ _ => Lex.total ..,fun _ _ _ _ _ _ => Lex.trans,?_⟩,ok⟩
  intro x _ y _
  obtain ⟨px,cx⟩ := plainRow_spec ok pos x
  obtain ⟨py,cy⟩ := plainRow_spec ok pos y
  obtain ⟨yes,q⟩ := Numeric.le_spec (plainRow r m x).out (plainRow r m y).out 0 m
  rw [Nat.zero_add] at yes
  have le : perRep m e ≤ perRep h e := Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ width) _) _) _
  exact ⟨yes.trans (lex_same px py),Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans cx le) (Nat.le_trans cy le)) _)
    (Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_left _ width) _))⟩

end Diameter.Names
