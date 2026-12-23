module

public import Diameter.Rotation.QNet

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {x y z : V} {S : D → Prop}

/-- The root has an arbitrary incident dart which is never used as
    a tree edge. All other chosen darts are oriented child to parent. -/
structure Tree (A : Layout V D) where
  dual : ∀ d, A.rev (A.rev d) = d
  root : V
  pick : V → D
  origin : ∀ v, A.vertex (pick v) = v
  depth : V → Nat
  zero : depth root = 0
  rise : ∀ v, v ≠ root → depth v = depth (A.End (pick v)) + 1

namespace Tree

variable (a : A.Tree)

def parent (v : V) := A.End (a.pick v)

def Up (d : D) := A.vertex d ≠ a.root ∧ a.pick (A.vertex d) = d

def on (d : D) := a.Up d ∨ a.Up (A.rev d)

def outside (d : D) := ¬ a.on d

def Within (S : D → Prop) := ∀ d, a.on d → S d

def Shallow (S : D → Prop) := ∀ d, S d → a.depth (A.vertex d) ≤ a.depth (A.End d)+1

theorem up_pick {x : V} (ne : x ≠ a.root) : a.Up (a.pick x) := by
  unfold Up
  rw [a.origin]
  exact ⟨ne,rfl⟩

theorem less {x : V} (ne : x ≠ a.root) : a.depth (a.parent x) < a.depth x :=
  Nat.lt_of_succ_le (Nat.le_of_eq (a.rise x ne).symm)

theorem positive {x : V} (ne : x ≠ a.root) : 0 < a.depth x :=
  Nat.zero_lt_of_lt (a.less ne)

theorem up_strict {d : D} (e : a.Up d) : a.depth (A.End d) < a.depth (A.vertex d) := by
  have h := a.less e.1
  unfold parent at h
  rw [e.2] at h
  exact h

theorem opposite {d : D} (e : a.Up d) : ¬ a.Up (A.rev d) := by
  intro rev
  have h := a.up_strict e
  have t := a.up_strict rev
  unfold End at *
  rw [a.dual] at t
  omega

theorem sym : A.Sym a.on := by
  intro d
  rw [on,on,a.dual,or_comm]

theorem sym_out : A.Sym a.outside := fun d => not_congr (a.sym d)

theorem pick_inj {x y : V} (e : a.pick x = a.pick y) : x = y := by
  rw [←a.origin x,←a.origin y,e]

theorem path (x : V) : A.Route a.on a.root x (a.depth x) := by
  by_cases eq : x = a.root
  · subst x
    rw [a.zero]
    exact .nil
  · have h := path (a.parent x)
    have hit : a.on (A.rev (a.pick x)) := (a.sym _).mp (.inl (a.up_pick eq))
    have q := Route.add _ hit h
    rw [End,a.dual,a.origin] at q
    rw [a.rise x eq]
    exact q
termination_by a.depth x
decreasing_by exact a.less eq

theorem spans (ok : A.Valid face) : A.Spans a.on := by
  intro P step x y p
  have h := ((a.path x).turn ok a.sym).concat (a.path y)
  exact h.follow P step p

theorem keeps {S : D → Prop} (sym : A.Sym S)
    (sub : ∀ v, v ≠ a.root → S (a.pick v)) : a.Within S := by
  have step : ∀ d, a.Up d → S d := by
    intro d e
    have h := sub _ e.1
    rwa [e.2] at h
  rintro d (e|e)
  · exact step d e
  · exact (sym d).mpr (step _ e)

end Tree

theorem bfs (ok : A.Valid face) (span : A.Spans S) (sym : A.Sym S) (x : V) :
    ∃ a : A.Tree, a.root = x ∧ a.Within S ∧ a.Shallow S := by
  have dist : ∀ v, ∃ i, A.Route S x v i ∧ ∀ j, A.Route S x v j → i ≤ j :=
    fun v => shortest span x v
  let level v := Classical.choose (dist v)
  have hit (v) : A.Route S x v (level v) := (Classical.choose_spec (dist v)).1
  have low (v) : ∀ j, A.Route S x v j → level v ≤ j := (Classical.choose_spec (dist v)).2
  have l : ∀ d, S d → level (A.End d) ≤ level (A.vertex d)+1 :=
    fun d e => low _ _ (.add d e (hit _))
  have r (d) (e : S d) : level (A.vertex d) ≤ level (A.End d)+1 := by
    have h := l (A.rev d) ((sym d).mp e)
    rw [End,ok.dual] at h
    exact h
  have pick (v) : ∃ d, A.vertex d = v ∧
      (v ≠ x → S d ∧ level v = level (A.End d)+1) := by
    by_cases eq : v = x
    · obtain ⟨d,h⟩ := ok.stars.full v
      exact ⟨d,h,fun ne => False.elim (ne eq)⟩
    · have p : ∀ {y i}, A.Route S x y i → y ≠ x → i = level y →
          ∃ d, A.vertex d = y ∧ (y ≠ x → S d ∧ level y = level (A.End d)+1) := by
        intro y i hy ne len
        cases hy with
        | nil => exact False.elim (ne rfl)
        | @add j d e q =>
          refine ⟨A.rev d,rfl,fun _ => ⟨(sym d).mp e,?_⟩⟩
          rw [show A.End (A.rev d) = A.vertex d by rw [End,ok.dual]]
          have := low _ _ q
          have := l d e
          omega
      exact p (hit v) eq rfl
  let a : A.Tree := ⟨ok.dual,x,fun v => Classical.choose (pick v),
    fun v => (Classical.choose_spec (pick v)).1,level,Nat.eq_zero_of_le_zero (low x 0 .nil),
    fun v h => ((Classical.choose_spec (pick v)).2 h).2⟩
  exact ⟨a,rfl,a.keeps sym (fun v ne => ((Classical.choose_spec (pick v)).2 ne).1),r⟩

end Planar.QCircuit.Layout
