module
public import Planar.QMetric
public import Planar.QSum

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V F D : Type} {n h f : Nat} {A : Layout V D} {face : D → F}
  {d e : D} {x y : V} {p q : D → Int}

def Anti (A : Layout V D) (p : D → Int) := ∀ d, p (A.rev d) = -p d

def grad (A : Layout V D) (u : V → Int) (d : D) := u (A.vertex d) - u (A.End d)

def pairSum (I : Index D h) (p q : D → Int) := add I.list (fun d => p d * q d)

def Circulation (A : Layout V D) (I : Index D h) (p : D → Int) :=
  A.Anti p ∧ ∀ u, pairSum I p (A.grad u) = 0

theorem grad_anti (ok : A.Valid face) (u : V → Int) : A.Anti (A.grad u) := by
  intro d
  rw [grad,End,ok.dual,grad,End]
  omega

theorem pair_flip (I : Index D h) (p q : D → Int) : pairSum I p q = pairSum I q p :=
  sum_ext (fun _ _ => Int.mul_comm ..)

theorem pair_add (I : Index D h) (p q r : D → Int) :
    pairSum I (fun d => p d+q d) r = pairSum I p r + pairSum I q r := by
  simp only [pairSum,Int.add_mul,add_plus]

theorem pair_sub (I : Index D h) (p q r : D → Int) :
    pairSum I (fun d => p d-q d) r = pairSum I p r - pairSum I q r := by
  simp only [pairSum,Int.sub_mul,add_sub]

theorem pair_all {X : Type} (I : Index D h) (xs : List X) (p : X → D → Int) (q : D → Int) :
    pairSum I (fun d => add xs (fun x => p x d)) q = add xs (fun x => pairSum I (p x) q) := by
  unfold pairSum
  simp only [←sum_right]
  exact sum_pair _ _ _

theorem dual_closed (ok : A.Valid face) (I : Index D h) (q : F → Int) :
    A.Circulation I ((A.mirror face).grad q) :=
  ⟨grad_anti ok.mirror q, fun u => cancel ok I u q⟩

noncomputable def pulse (A : Layout V D) (d e : D) : Int := light (e=d)-light (e=A.rev d)

theorem pulse_at (ok : A.Valid face) (d : D) : A.pulse d d = 1 := by
  simp [pulse,light,Ne.symm (ok.different d)]

theorem pulse_anti (ok : A.Valid face) (d : D) : A.Anti (A.pulse d) := by
  intro e
  have l : A.rev e = d ↔ e = A.rev d :=
    ⟨fun h => by rw [←h,ok.dual],fun h => by rw [h,ok.dual]⟩
  have r : A.rev e = A.rev d ↔ e = d :=
    ⟨fun h => by rw [←ok.dual e,h,ok.dual],fun h => by rw [h]⟩
  simp only [pulse,l,r]
  omega

theorem pair_pulse (ok : A.Valid face) (I : Index D h) (d : D) (q : D → Int) :
    pairSum I (A.pulse d) q = q d - q (A.rev d) := by
  have u := ok.different d
  rw [pairSum,add_two I _ (Ne.symm u),pulse_anti ok d,pulse_at ok]
  · simp; omega
  · intro e a b
    simp [pulse,light,a,b]

namespace Tree

variable (a : A.Tree)

noncomputable def current (x : V) (d : D) :=
  light (a.Up d ∧ a.Under (A.vertex d) x) -
    light (a.Up (A.rev d) ∧ a.Under (A.End d) x)

theorem antisym (x : V) : A.Anti (a.current x) := by
  intro d
  rw [current,current,End,a.dual,End]
  omega

theorem unit (x : V) (d : D) : -1 ≤ a.current x d ∧ a.current x d ≤ 1 := by
  unfold current light
  split <;> split <;> omega

theorem root_current (d : D) : a.current a.root d = 0 := by
  have e (t) : ¬(a.Up t ∧ a.Under (A.vertex t) a.root) := by
    rintro ⟨u,h⟩
    have v := h.lt u.1
    rw [a.zero] at v
    omega
  rw [current,End,light,ite_eq_right (e _),light,ite_eq_right (e _),Int.sub_self]

theorem down_plus (ne : x ≠ a.root) (d : D) :
    light (a.Up d ∧ a.Under (A.vertex d) x) =
    light (a.Up d ∧ a.Under (A.vertex d) (a.parent x)) + light (d = a.pick x) := by
  by_cases t : d = a.pick x
  · subst d
    have u := a.up_pick ne
    simp [light,a.origin,u,Under.self,a.parent_ne ne]
  · have h : (a.Up d ∧ a.Under (A.vertex d) x) ↔
        (a.Up d ∧ a.Under (A.vertex d) (a.parent x)) := by
      refine ⟨fun p => ⟨p.1,(p.2.above ?_).2⟩,fun p => ⟨p.1,.child _ ne p.2⟩⟩
      exact fun e => t ((p.1.2.symm).trans (congrArg a.pick e))
    rw [propext h,show light (d = a.pick x) = 0 by simp [light,t],Int.add_zero]

theorem current_step (ne : x ≠ a.root) :
    a.current x = fun d => a.current (a.parent x) d + A.pulse (a.pick x) d := by
  funext d
  have k : A.rev d = a.pick x ↔ d = A.rev (a.pick x) :=
    ⟨fun h => by rw [←h,a.dual],fun h => by rw [h,a.dual]⟩
  simp only [current,End,a.down_plus ne d,a.down_plus ne (A.rev d),pulse,k]
  omega

theorem pairing (ok : A.Valid face) (I : Index D h) (u : V → Int) (x : V) :
    pairSum I (a.current x) (A.grad u) = 2*(u x-u a.root) := by
  by_cases ne : x = a.root
  · subst x
    simp only [pairSum,a.root_current,Int.zero_mul,Int.sub_self,Int.mul_zero]
    exact add_zero _ _ (fun _ _ => rfl)
  · rw [a.current_step ne,pair_add,pairing ok I u (a.parent x),pair_pulse ok,
        grad_anti ok,grad,a.origin]
    unfold parent
    omega
termination_by a.depth x
decreasing_by exact a.less ne

end Tree
end Planar.QCircuit.Layout
