module
public import Reach.VisitTargets

@[expose] public section

/-! Construct the second DFS forest. Unique incoming arcs force the original tree and attach the new leaves. Only original roots are seeded. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

variable {B : State} {H : Wave.Arcs} {R : List Nat}

structure Expansion (A : State) (E H : Wave.Arcs) (R : List Nat) : Prop where
  view : View A E
  arcs : ∀ z, z ∈ H ↔ ∃ a : Branch A E, arc a = z
  seeds : ∀ x, x ∈ R ↔ ∃ r, Root A r ∧ real r=x

structure Second (A : State) (E : Wave.Arcs) (B : State) (H : Wave.Arcs) : Prop where
  g : View A E
  forest : Forest B H
  nodes : ∀ ⦃x⦄, has A x → has B (real x)
  root : ∀ ⦃x⦄, Root A x → Root B (real x)
  edge : ∀ a : Branch A E, child B (real (src a)) (target a)

namespace Expansion
variable (w : Expansion A E H R)
include w

theorem present (a : Branch A E) : Wave.arc H (real (src a)) (target a) :=
  (w.arcs _).mpr ⟨_,rfl⟩

theorem tree_step (c : child A x y) : Wave.arc H (real x) (real y) := by
  have a := w.present (tree E c)
  rw [w.view.tree_id] at a; exact a

theorem active (p : has A x) : has (visit H R) (real x) := by
  obtain ⟨r,h,u⟩ := w.view.root_at p
  have v := w.view.descend u
  clear u p
  induction v with
  | nil => exact seeded H ((w.seeds _).mpr ⟨r,h,rfl⟩)
  | step _ e ih => exact ((inspected H R).neighbor ih (w.tree_step e)).1

theorem rooted (h : Root A r) : Root (visit H R) (real r) := by
  have k := w.active h.1
  refine ⟨k,?_⟩
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,a⟩ := (inspected H R).up k n
  obtain ⟨t,v⟩ := (w.arcs _).mp a
  exact w.view.not_seed h t (congrArg Prod.snd v)

theorem attached (a : Branch A E) : child (visit H R) (real (src a)) (target a) := by
  have m := (inspected H R).neighbor (w.active (w.view.from_arm a)) (w.present a)
  refine ⟨m.1,?_,w.view.distinct_end a⟩
  have n : par (visit H R) (target a) ≠ target a := by
    intro p
    obtain ⟨r,h,u⟩ := (w.seeds _).mp (root_visited rfl (x:=target a) ⟨m.1,p⟩)
    exact w.view.not_seed h a u.symm
  obtain ⟨_,_,b⟩ := (inspected H R).up m.1 n
  obtain ⟨t,v⟩ := (w.arcs _).mp b
  have e : target t = target a := congrArg Prod.snd v
  have q := w.view.target_inj e
  subst t; exact congrArg Prod.fst v.symm

theorem result : Second A E (visit H R) H :=
  ⟨w.view,inspected H R,fun {_} p => w.active p,fun {_} h => w.rooted h,w.attached⟩

end Expansion

end Reach.DF
