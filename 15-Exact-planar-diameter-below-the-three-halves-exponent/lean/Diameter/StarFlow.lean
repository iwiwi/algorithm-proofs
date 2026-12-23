module

public import Diameter.Stars

@[expose] public section

namespace Diameter.Cluster

open Planar.QCircuit
open scoped Classical

variable {D F : Type} {A : Layout F D} {t : A.Tree} {P : Ports D} {o : D}
  {node : F → Row D F} {vs : List F} {f : Nat} {x y : F} {d : D}

noncomputable def pulse (d e : D) : Int := if e = d then 1 else 0

theorem pulse_sum (u : (node x).rim.Nodup) (d : D) :
    score (pulse d) (node x) = if d ∈ (node x).rim then 1 else 0 := by
  unfold score
  split
  · rename_i m
    rw [add_perm (List.perm_cons_erase m),cons,add_zero]
    · simp [pulse]
    intro e he
    simp [pulse,(u.mem_erase_iff.mp he).1]
  rename_i miss
  apply add_zero
  intro e he
  have ne : e ≠ d := fun z => miss (z ▸ he)
  simp [pulse,ne]

theorem pulse_here (s : Stars t node) (ne : x ≠ t.root) (on : t.on d) :
    score (pulse d) (node x) = if A.vertex d = x then 1 else 0 := by
  rw [pulse_sum (s.unique _ ne)]
  simp only [s.mem x ne,on,true_and]

theorem path_flow (s : Stars t node) (rev : P.rev = A.rev) (x : F) :
    ∃ v, Balanced P v ∧ ∀ y, y ≠ t.root →
      score v (node y) = if x = y then 1 else 0 := by
  by_cases base : x = t.root
  · refine ⟨fun _ => 0,by intro d; simp,fun y hy => ?_⟩
    have ne : x ≠ y := fun e => hy (e.symm.trans base)
    rw [ite_eq_right ne]
    exact add_zero _ _ (fun _ _ => rfl)
  obtain ⟨v,sk,old⟩ := path_flow s rev (t.parent x)
  let d := t.pick x
  let b := A.rev d
  have on : t.on d := .inl (t.up_pick base)
  refine ⟨fun e => v e + (pulse d e - pulse b e),?_,?_⟩
  · intro e
    have a : P.rev e = d ↔ e = b := by
      rw [rev]
      exact ⟨fun h => by rw [←t.dual e,h],by intro h; rw [h]; exact t.dual _⟩
    have c : P.rev e = b ↔ e = d := by
      rw [rev]
      exact ⟨fun h => by rw [←t.dual e,h]; exact t.dual _,fun h => congrArg A.rev h⟩
    simp only [sk e,pulse,a,c]
    omega
  intro y hy
  have one := pulse_here s hy on
  have two := pulse_here s hy ((t.sym _).mp on)
  have eq : A.vertex d = x := t.origin x
  rw [eq] at one
  change score (pulse b) (node y) = if t.parent x = y then 1 else 0 at two
  rw [score,add_plus,add_sub]
  rw [score] at one two
  rw [one,two,show add (node y).rim v = _ from old y hy]
  omega
termination_by t.depth x
decreasing_by exact t.less base

theorem Stars.valid (s : Stars t node) (l : Listing t vs) (I : Index F f)
    (rev : P.rev = A.rev) (only : ∀ d, t.on d → A.vertex d = t.root → d = o) :
    Valid P o (vs.map node) := by
  have away := fun y (m : y ∈ vs) => (l.mem y).mp m
  refine ⟨?_,s.sparse l I,s.nodup l.once away,?_,?_⟩
  · intro a m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact s.bound _ (away x h)
  · intro d m
    rw [rev]
    exact s.mate l only m
  intro a m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,sk,flow⟩ := path_flow s rev x
  refine ⟨v,sk,mass_single l.once h ?_,by rw [flow x (away _ h)]; simp⟩
  intro y hy
  rw [flow y (away _ hy)]
  split
  · rename_i e; simp [e]
  next ne => simp [Ne.symm ne]

theorem Stars.hits (s : Stars t node) (l : Listing t vs)
    {v : D → Int} (w : D → Meter Int) (ne : x ≠ t.root)
    (unique : ∀ y, y ≠ t.root → (score v (node y) ≠ 0 ↔ y = x)) :
    Hits w v x (vs.map node) := by
  have away := fun y (m : y ∈ vs) => (l.mem y).mp m
  refine ⟨mass_single l.once ((l.mem _).mpr ne) (fun y hy => unique y (away y hy)),?_⟩
  intro a m hit
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
  rw [s.leaf y (away y h)]
  exact (unique y (away y h)).mp hit

end Diameter.Cluster
