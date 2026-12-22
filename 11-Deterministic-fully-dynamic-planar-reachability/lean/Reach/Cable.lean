module
public import Reach.WagnerSphere
public import Reach.FiberCount
public import Reach.Arbo

@[expose] public section

/-! Finite undirected trees presented by a list of pairs. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

abbrev Cable (E X : Type) := E → X × X

def joins (m : Cable E X) (e : E) (x y : X) := m e = (x,y) ∨ m e = (y,x)

variable {m : Cable E X} {e : E} {A B : PredV E} {P : PredV X}

theorem joins.swap (j : joins m e x y) : joins m e y x := j.symm

theorem joins.meet (j : joins m e x y) (k : joins m e z t) (n : x ≠ z) :
    y = z ∧ x = t := by unfold joins at *; grind

def wire (m : Cable E X) (A : PredV E) (x y : X) :=
  ∃ e, A e ∧ joins m e x y

theorem wire.swap (j : wire m A x y) : wire m A y x :=
  let ⟨e,f,h⟩ := j
  ⟨e,f,h.swap⟩

theorem back {N : Rel X} (sym : ∀ ⦃a b⦄, N a b → N b a) (p : Path N x y) : Path N y x := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact (Path.edge (sym e)).trans ih

theorem color {N : Rel X} (p : Path N x y) (u : X → V)
    (ok : ∀ a b, N a b → u a = u b) : u x = u y := by
  induction p with
  | nil => rfl
  | step _ e ih => exact ih.trans (ok _ _ e)

def connected (N : Rel X) := ∀ x y, Path N x y

def inner (m : Cable E X) (A : PredV E) (P : PredV X) :=
  fun i => A i ∧ P (m i).1 ∧ P (m i).2

theorem cross {N : Rel X} (p : Path N x y) (a : P x) (b : ¬P y) :
    ∃ u v, P u ∧ ¬P v ∧ N u v := by
  induction p with
  | nil => exact (b a).elim
  | @step u v _ e ih =>
    by_cases k : P u
    · exact ⟨u,v,k,b,e⟩
    exact ih k

theorem join_charge [Listed X] [Listed E] {P : PredV X} (h : connected (wire m A)) (a : P x) :
    pop X + size (inner m A P) ≤ size P + size A := by
  by_cases c : ∀ v, P v
  · have q : size P = pop X :=
      (size_ext (B:=fun _ => True) (fun v => iff_true_intro (c v))).trans (size_all _)
    rw [q]; exact Nat.add_le_add_left (size_mono fun _ b => b.1) _
  obtain ⟨y,g⟩ := Classical.not_forall.mp c
  obtain ⟨u,v,k,t,i,s,j⟩ := cross (h x y) a g
  let Q := fun z => z = v ∨ P z
  have n : size Q = size P + 1 := size_add t
  have lt : size (inner m A P) < size (inner m A Q) := by
    apply size_lt (fun z q => ⟨q.1,.inr q.2.1,.inr q.2.2⟩)
    refine ⟨i,?_⟩
    unfold inner Q
    rcases j with j|j <;> simp [j,k,t,s]
  have w := join_charge (P:=Q) h (Or.inr a : Q x)
  omega
termination_by pop X - size P
decreasing_by
  have l : size Q ≤ size (fun _ => True) := size_mono (fun _ _ => trivial)
  rw [size_all] at l
  change pop X - size Q < pop X - size P
  omega

theorem tree_size [Listed X] [Listed E] (h : connected (wire m A)) (x : X) :
    pop X ≤ size A + 1 := by
  have a := join_charge (P:=fun z => z=x) h (x:=x) rfl
  have l := size_solo (A:=fun z => z=x) (fun _ _ k t => k.trans t.symm)
  omega

end Reach.Paths
