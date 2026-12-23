module

public import Diameter.Sizes

@[expose] public section

/-!
# Materializing only requested rows

For singleton blocks all target-site pairs fit the intermediate budget.
Start every requested row at zero and apply the singleton edits. This
avoids a pass per unit of weight on the full exterior at these levels.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Planar.Credit RowPlan Names Rope

variable {X Y F V : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k N : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  (l : Panel r o p k) (I : Index V N) (y : V → r.V p)

def independent : Meter (RowPlan.Data V) :=
  let a := Slots.store I (fun x => initialEdits (l.base (y x)))
  ⟨⟨fun _ => none, Slots.atKey I a.out⟩,a.work+3⟩

def readCost (N b k : Nat) := 2+(b+1+(1+(2+(Cofacial.price k+2))*b)+4)*N+3

theorem independent_work :
    (l.independent I y).work ≤ readCost N l.sites.b k := by
  exact Nat.add_le_add_right (Slots.cost I
    (g:=fun x => initialEdits (l.base (y x)))
    (fun x => init_work _ (fun _ => l.price _ _))) _

theorem independent_ok {P : Nat} (hi : ∀ d, o.w d ≤ (P : Int)) :
    RowPlan.Valid (l.independent I y).out I.list (l.rows y) (fun _ => 0)
      (l.sectionAt.vertices.n*P) (l.sites.b*N) := by
  refine ⟨List.pairwise_of_forall (by intros; exact Int.le_refl _),I.unique,
    (fun _ _ x => by cases x),fun x => l.dist_bound hi (y x),?_,?_,?_⟩
  · intro x
    simp only [independent,Slots.load]
    exact init_fits _ (l.dist_bound hi (y x))
  · intro x i
    simp only [independent,Slots.load,previous,init_at,Int.zero_add]
    rfl
  simp only [independent,Slots.load,init_length]
  rw [total_const,I.length]
  omega

def explicitRows : Meter (Book × (V → Rope)) :=
  let a := l.independent I y
  (RowPlan.solve I a.out I.list l.sites.b k).add (a.work+N+4)

def explicitCost (v N b k P : Nat) :=
  readCost N b k+N+4+RowPlan.fee N k (v*P) (b*N)

theorem explicit_spec {P : Nat} (hi : ∀ d, o.w d ≤ (P : Int)) (lim : N ≤ 2^k)
    (room : 2*l.sites.b ≤ 2^k) :
    let z := l.explicitRows I y
    Stored z.out.1 k z.out.2 (l.rows y) ∧
      z.work ≤ explicitCost l.sectionAt.vertices.n N l.sites.b k P := by
  obtain ⟨a,_,w⟩ := RowPlan.spec I lim (l.independent_ok I y hi) (List.Perm.refl _)
  refine ⟨⟨a.sound,a.ok,room,?_,?_⟩,Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (l.independent_work I y) _) _) w⟩
  · intro x i
    rw [explicitRows,Meter.add_out,a.eq _ _ (by omega),Probe.doubled,dite_eq_left i.isLt]
  intro x i
  rw [explicitRows,Meter.add_out,a.eq _ _ (by omega),Probe.doubled,
    dite_eq_right (by omega),dite_eq_left (by omega)]
  exact congrArg (l.rows y x) (Fin.ext (Nat.add_sub_cancel_left _ _))

def materialize (pos : 0 < l.sites.b) (a : Sizes) : Meter (Book × (V → Rope)) :=
  if a.T = 1 then (l.explicitRows I y).add 2 else
    let q := l.strings pos a.P a.W
    ⟨(q.out.1,q.out.2 ∘ y),q.work+2⟩

def materialCost (N : Nat) (a : Sizes) :=
  (if a.T = 1 then explicitCost l.sectionAt.vertices.n N l.sites.b k a.P
   else stringCost l.sectionAt.vertices.n l.sectionAt.darts.n l.rim.m l.sites.b k a.P a.W)+2

theorem materialize_spec (S : G.Sphere face n h f) {a : Sizes} {ht : X → Nat}
    (grade : Graded o a.W ht) (hi : ∀ d, o.w d ≤ (a.P : Int))
    (conn : Reaches o.original) (pos : 0 < l.sites.b) (space : 16*(n+h+f+1) < 2^k)
    (real : ∀ x, r.genuine o (y x)) (lim : N < 2^k) :
    let z := l.materialize I y pos a
    Stored z.out.1 k z.out.2 (l.rows y) ∧ z.work ≤ l.materialCost N a := by
  have := dart_bound u S.darts
  have := l.rim.bound
  have := l.sites.bound
  rw [materialize,materialCost]
  split
  · obtain ⟨s,c⟩ := l.explicit_spec I y hi (Nat.le_of_lt lim) (by omega)
    exact ⟨s,by rw [Meter.add_work];omega⟩
  have q := l.strings_spec S grade hi conn pos space
  exact ⟨l.stored (l.localRows q.1 (by omega)) real,Nat.add_le_add_right q.2.2 _⟩

end Diameter.Opening.Panel
