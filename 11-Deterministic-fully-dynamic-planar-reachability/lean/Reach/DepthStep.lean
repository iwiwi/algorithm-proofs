module
public import Reach.DepthValues

@[expose] public section

/-! Uniform term for one call or closing frame. A successful call pays for a copy of its outgoing stack segment. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

variable {Q : I → Job} {S : I → State} {R : I → Stack} {A : I → Event}
  {P Z C : I → Nat} {D : I → Tree (List Nat)} {L : I → Wave.Arcs}

theorem ask_fast : Fast request :=
  fun q => (flag _ true).pair (q.first.pair (q.second.pair (constant _ 0)))

theorem init_stack (q : Quick Γ L) :
    Makes Γ (fun i => (L i).map request) (fun i => (L i).length) :=
  q.map (m:=fun _ => request) (fun _ _ _ _ _ u => ask_fast u)

theorem tab_save {A : I → Info} (s : Quick Γ S) (q : Quick Γ Z) (v : Quick Γ A) :
    Quick Γ (fun i => save (S i) (Z i) (A i)) :=
  (s.first.save (q.pair v)).pair s.second.succ

theorem run_open (d : Quick Γ D) (s : Quick Γ S) (p : Quick Γ P) (z : Quick Γ Z)
    (r : Quick Γ R) :
    Makes Γ (fun i => openCall (S i) (P i) (Z i) (D i) (R i))
      (fun i => ((D i).bucket (Z i)).length) := by
  have v := tab_save s z (p.pair (s.second.pair s.second))
  have a := ((flag _ false).pair (p.pair (z.pair s.second))).cons r
  have u := (d.bucket z).map (m:=fun i x => request (Z i,x)) (fun _ _ _ w _ q =>
    ask_fast ((w.get z).pair q))
  apply (v.cost _).pair
  unfold requests
  simp only [List.map_map]
  apply u.join
  intro J Δ π t q
  exact (q.append (t.get a)).relax (by intro j; simp)

def one (D : Tree (List Nat)) (S : State) (a : Event) (r : Stack) :=
  if a.1 then (if (S.1.get a.2.2.1).isSome then (S,r)
    else openCall S a.2.1 a.2.2.1 D r)
  else (leave S a.2.1 a.2.2.1 a.2.2.2,r)

def fee (D : Tree (List Nat)) (S : State) (a : Event) :=
  if a.1 then (if (S.1.get a.2.2.1).isSome then 0
    else (D.bucket a.2.2.1).length)
  else 0

theorem run_one (d : Quick Γ D) (s : Quick Γ S) (a : Quick Γ A) (r : Quick Γ R) :
    Makes Γ (fun i => one (D i) (S i) (A i) (R i)) (fun i => fee (D i) (S i) (A i)) := by
  have p := a.second.first
  have z := a.second.second.first
  have c := a.second.second.second
  apply a.first.test
  · apply ((s.first.get z).isSome.on _).test
    · exact (((s.pair r).on _).on _).congr (by
        intro j; rw [one,ite_eq_left j.val.property,ite_eq_left j.property]) |>.cost _
    exact (((run_open d s p z r).on _).on _ |>.congr (by
      intro j; rw [one,ite_eq_left j.val.property,ite_eq_right (Bool.eq_false_iff.mp j.property)])).relax
      (by intro j; rw [fee,ite_eq_left j.val.property,ite_eq_right (Bool.eq_false_iff.mp j.property)]; exact Nat.le_refl _)
  have v := (tab_save s z (p.pair (c.pair s.second))).pair r
  exact ((v.on _).congr (by intro j; rw [one,ite_eq_right (Bool.eq_false_iff.mp j.property)]; rfl)).cost _

theorem step_eq {D : Tree (List Nat)} {q : Job} {a : Event} {r : Stack} (h : q.2 = a::r) :
    step D q = one D q.1 a r ∧ cost D q = fee D q.1 a := by
  obtain ⟨f,p,x,c⟩ := a
  cases f <;> simp [step,cost,h,one,fee]

theorem run_step (d : Quick Γ D) (q : Quick Γ Q) :
    Makes Γ (fun i => step (D i) (Q i)) (fun i => cost (D i) (Q i)) := by
  apply q.second.listCases
  · intro J Δ π t e
    exact ((t.get q).congr (by intro j; rw [step,e])).cost _
  intro J Δ π x r t e a l
  exact ((run_one (t.get d) (t.get q.first) a l).congr
    (fun j => (step_eq (e j)).1.symm)).relax (fun j => Nat.le_of_eq (step_eq (e j)).2.symm)

end Reach.DF
