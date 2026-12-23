module

public import Diameter.Many.Filter
public import Diameter.Hub.Vectors

@[expose] public section

/-!
# Every walk is covered by the core or a layer
-/

namespace Diameter.Many

open Planar.QCircuit

variable {X : Type} {n : Nat} {I : Index X n} {G H : Graph X} {Z : X → X → Int}
    {os : List X} {l : X → Layer} {x y : X}

structure Spokes (G H : Graph X) (os : List X) : Prop where
  project : Simulates G H id
  contact : ∀ x y c, G x y c → H x y c ∨ ∃ o ∈ os, x = o ∨ y = o

def Distances (I : Index X n) (G : Graph X) (o : X) (l : Layer) :=
  (∀ x, Shortest G x o (Slots.atKey I l.1 x)) ∧
    (∀ y, Shortest G o y (Slots.atKey I l.2 y))

theorem at_core (ws : List Layer) : lower I Z ws x y ≤ Z x y := by
  induction ws with
  | nil => exact Int.le_refl _
  | cons w ws ih => exact Int.le_trans (Int.min_le_left ..) ih

theorem at_vertex {w : Layer} {ws : List Layer} (m : w ∈ ws) :
    lower I Z ws x y ≤ Slots.atKey I w.1 x + Slots.atKey I w.2 y := by
  induction ws with
  | nil => simp at m
  | cons a ws ih =>
    rcases List.mem_cons.mp m with rfl|q
    · exact Int.min_le_right ..
    exact Int.le_trans (Int.min_le_left ..) (ih q)

theorem covers (s : Spokes G H os) {x y : X} {c : Int} (walk : Walk G x y c) :
    Walk H x y c ∨ ∃ o ∈ os, ∃ i j, Walk G x o i ∧ Walk G o y j ∧ c = i+j := by
  induction walk with
  | nil => exact .inl (.nil _)
  | @step x y z c d e q ih =>
    rcases s.contact _ _ _ e with h|⟨o,m,rfl|rfl⟩
    · rcases ih with u|⟨o,m,i,j,u,v,rfl⟩
      · exact .inl (.step h u)
      exact .inr ⟨o,m,_,_,.step e u,v,by omega⟩
    · exact .inr ⟨x,m,_,_,.nil _,.step e q,by omega⟩
    exact .inr ⟨y,m,_,_,.one e,q,rfl⟩

theorem attained (a : Simulates G H id) (r : Realizes H Z)
    (p : ∀ o, Distances I G o (l o)) (os : List X) :
    ∃ c, Walk G x y c ∧ c ≤ lower I Z (os.map l) x y := by
  induction os with
  | nil => exact (r x y).1.project a
  | cons o os ih =>
    obtain ⟨c,q,e⟩ := ih
    rw [List.map_cons,lower,cap]
    let i := (p o).1 x
    let j := (p o).2 y
    by_cases t : c ≤ Slots.atKey I (l o).1 x + Slots.atKey I (l o).2 y
    · exact ⟨c,q,by omega⟩
    exact ⟨_,i.1.append j.1,by omega⟩

theorem cut (s : Spokes G H os) (r : Realizes H Z)
    (p : ∀ o, Distances I G o (l o)) : Realizes G (lower I Z (os.map l)) := by
  intro x y
  have lo (c) (q : Walk G x y c) : lower I Z (os.map l) x y ≤ c := by
    rcases covers s q with a|⟨o,m,i,j,a,b,rfl⟩
    · exact Int.le_trans (at_core _) ((r x y).2 _ a)
    apply Int.le_trans (at_vertex (List.mem_map_of_mem (f:=l) m))
    exact Int.add_le_add (((p o).1 x).2 _ a) (((p o).2 y).2 _ b)
  obtain ⟨c,q,e⟩ := attained (x:=x) (y:=y) s.project r p os
  exact ⟨(Int.le_antisymm e (lo c q)) ▸ q,lo⟩

end Diameter.Many
