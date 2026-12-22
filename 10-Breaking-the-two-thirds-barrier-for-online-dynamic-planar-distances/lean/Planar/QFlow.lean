module
public import Planar.QTight

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V F D : Type} {n h f : Nat} {A : Layout V D} {face : D → F}
  {d e : D} {x y : V} {p q : D → Int} {I : Index D h} {a : A.Tree}

theorem Anti.sub (hp : A.Anti p) (hq : A.Anti q) : A.Anti (fun d => p d - q d) := by
  intro d
  dsimp only
  rw [hp d,hq d]
  omega

theorem Circulation.sub (hp : A.Circulation I p) (hq : A.Circulation I q) :
    A.Circulation I (fun d => p d - q d) := by
  refine ⟨hp.1.sub hq.1,fun u => ?_⟩
  rw [pair_sub,hp.2,hq.2,Int.sub_self]

theorem Circulation.tree (ok : A.Valid face) (cur : A.Circulation I p)
    (inside : ∀ d, p d ≠ 0 → a.on d) (d) : p d = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨P,t,cut⟩ := a.divider (inside d h)
  let u := light ∘ P
  have z : ∀ e, e ≠ d → e ≠ A.rev d → p e * A.grad u e = 0 := by
    intro e ne nt
    by_cases b : p e = 0
    · rw [b,Int.zero_mul]
    · have eq : P (A.vertex e) = P (A.End e) :=
        Classical.byContradiction (fun k => (cut _ (inside _ b) k).elim ne nt)
      simp [u,grad,eq]
  have s := cur.2 u
  rw [pairSum,add_two I _ (Ne.symm (ok.different d)) z,cur.1 d,
    grad_anti ok,Int.neg_mul_neg] at s
  have c : A.grad u d ≠ 0 := distinct t
  have g := Int.mul_ne_zero h c
  omega

namespace Tree
variable (t : A.Tree) (r : D → Int)

noncomputable def integrate (x : V) : Int :=
  if _ne : x ≠ t.root then r (t.pick x) + integrate (t.parent x) else 0
termination_by t.depth x
decreasing_by exact t.less _ne

theorem integrate_up (h : t.Up d) : A.grad (t.integrate r) d = r d := by
  rw [grad,integrate,dite_eq_left h.1,parent,h.2]
  omega

theorem exact_grad (ok : A.Valid face) (u : A.Anti r) (h : t.on d) :
    A.grad (t.integrate r) d = r d := by
  rcases h with k|k
  · exact t.integrate_up r k
  · have e := t.integrate_up r k
    rw [grad_anti ok,u d] at e
    omega

end Tree

theorem Circulation.integrate (G : A.Sphere face n h f) (closed : A.Circulation G.darts p) :
    ∃ q : F → Int, ∀ d, p d = (A.mirror face).grad q d := by
  obtain ⟨d⟩ := G.witness
  obtain ⟨a,_,_,b,_,ab⟩ := seeds G (A.vertex d) (face d)
  let r := b.integrate p
  have z := closed.sub (dual_closed G.toValid G.darts r)
  have inside (e) (ne : p e - (A.mirror face).grad r e ≠ 0) : a.on e := by
    apply (ab.cover e).resolve_right
    intro s
    exact ne (Int.sub_eq_zero.mpr (b.exact_grad _ G.toValid.mirror closed.1 s).symm)
  exact ⟨r,fun e => Int.sub_eq_zero.mp (z.tree G.toValid inside e)⟩

variable {w : D → Nat} {δ : V → V → Nat} {z : V}

noncomputable def sent (A : Layout V D) (w : D → Nat) (δ : V → V → Nat) (x z : V) (d : D) :=
  light (A.Uses w δ z d x) - light (A.Uses w δ z (A.rev d) x)

theorem sent_anti (ok : A.Valid face) (w : D → Nat) (δ : V → V → Nat) (x z : V) :
    A.Anti (A.sent w δ x z) := by
  intro d
  rw [sent,sent,ok.dual]
  omega

namespace Distances
variable (E : A.Distances w δ)
include E

theorem sent_eq (dir : A.Directed w δ z a) (x : V) :
    A.sent w δ x z = a.current x := by
  funext d
  simp only [sent,E.uses_iff dir,Tree.current,End]

theorem pairing (ok : A.Valid face) (c : A.Canonical w) (I : Index D h)
    (x z : V) (u : V → Int) : pairSum I (A.sent w δ x z) (A.grad u) = 2*(u x-u z) := by
  obtain ⟨a,p⟩ := E.directed ok c z
  rw [E.sent_eq p,a.pairing ok,p.root]

theorem sent_one (ok : A.Valid face) (c : A.Canonical w) (x z : V) (d : D) :
    -1 ≤ A.sent w δ x z d ∧ A.sent w δ x z d ≤ 1 := by
  obtain ⟨a,p⟩ := E.directed ok c z
  rw [E.sent_eq p]
  exact a.unit _ _

theorem sent_pos (ok : A.Valid face) (c : A.Canonical w) (x z : V) (d : D) :
    A.sent w δ x z d = 1 ↔ A.Uses w δ z d x := by
  obtain ⟨a,p⟩ := E.directed ok c z
  by_cases u : A.Uses w δ z d x
  · have no : ¬ A.Uses w δ z (A.rev d) x :=
      fun v => a.opposite ((E.uses_iff p x d).mp u).1 ((E.uses_iff p _ _).mp v).1
    simp [sent,light,u,no]
  · simp only [sent,light,ite_eq_right u]
    split <;> simp_all

theorem sent_ne (ok : A.Valid face) (c : A.Canonical w) (x z : V) (d : D) :
    A.sent w δ x z d ≠ 0 ↔ A.Uses w δ z d x ∨ A.Uses w δ z (A.rev d) x := by
  have r := E.sent_pos ok c x z (A.rev d)
  rw [sent_anti ok] at r
  have e := E.sent_pos ok c x z d
  have h := E.sent_one ok c x z d
  rw [←r,←e]
  omega

end Distances
end Planar.QCircuit.Layout
