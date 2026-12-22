module
public import Planar.QCurrent
public import Planar.QGram

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V F D : Type} {n h f pad : Nat} {A : Layout V D} {face : D → F}
  {d e : D} {x y : V} {p q : D → Int}

theorem sum_divides {U : Type} (L : List U) (p : U → Int) (b : Int)
    (h : ∀ x ∈ L, b ∣ p x) : b ∣ add L p := by
  induction L with
  | nil => exact Int.dvd_zero _
  | cons x xs ih =>
    rw [cons]
    exact Int.dvd_add (h _ (List.mem_cons_self ..)) (ih (fun _ t => h _ (List.mem_cons_of_mem _ t)))

theorem times_divides {a b : Int} (c : Int) (p : a ∣ b) : a ∣ b*c := by
  obtain ⟨m,rfl⟩ := p
  exact ⟨m*c,Int.mul_assoc ..⟩

theorem sum_abs {U : Type} {L : List U} {p : U → Int} {b : Int}
    (bound : ∀ x ∈ L, -b ≤ p x ∧ p x ≤ b) :
    -(L.length*b) ≤ add L p ∧ add L p ≤ L.length*b := by
  have lo := sum_le (p:=fun _ => -b) (fun x t => (bound x t).1)
  have hi := sum_le (q:=fun _ => b) (fun x t => (bound x t).2)
  rw [sum_const,Int.mul_neg] at lo
  rw [sum_const] at hi
  exact ⟨lo,hi⟩

namespace Tree
variable (a : A.Tree) (I : Index V n)

noncomputable def drain (d : D) := add I.list (fun x => a.current x d)

theorem drain_anti : A.Anti (a.drain I) := by
  intro d
  have h := add_plus I.list (fun x => a.current x (A.rev d)) (fun x => a.current x d)
  rw [add_zero _ _ (fun x _ => by change a.current x (A.rev d)+a.current x d = 0; rw [a.antisym]; omega)] at h
  unfold drain
  omega

theorem drain_bound (d : D) : -(n:Int) ≤ a.drain I d ∧ a.drain I d ≤ n := by
  simpa only [drain,I.length,Int.mul_one] using
    sum_abs (L:=I.list) (p:=fun x => a.current x d) (b:=1) (fun x _ => a.unit x d)

theorem drain_sum (ok : A.Valid face) (J : Index D h) (Q : V → Prop) (miss : ¬Q a.root) :
    pairSum J (a.drain I) (A.grad (fun v => light (Q v))) = 2*(I.count Q:Int) := by
  unfold drain
  rw [pair_all]
  have zero : light (Q a.root) = 0 := by simp [light,miss]
  simp only [a.pairing ok,zero,Int.sub_zero,sum_left,count_light]

end Tree

def Flat (A : Layout V D) (pad : Nat) (p : D → Int) (u : V → Int) (d : D) :=
  (pad:Int) ∣ p d - A.grad u d

theorem flat_sym (ok : A.Valid face) (anti : A.Anti p) (u : V → Int) (pad : Nat) :
    A.Sym (A.Flat pad p u) := by
  intro d
  rw [Flat,Flat,anti d,grad_anti ok,show -p d - -A.grad u d = -(p d - A.grad u d) by omega,
    Int.dvd_neg]

variable (G : A.Sphere face n h f) (b : (A.mirror face).Tree)

theorem drain_cut (large : 2*f < pad) (u : V → Int) (Q : F → Prop)
    (miss : ¬ Q b.root) (pos : ∃ y, Q y) :
    ∃ d, A.Cross face Q d ∧ ¬ A.Flat pad (b.drain G.faces) u d := by
  apply Classical.byContradiction
  intro no
  let r := (A.mirror face).grad (fun x => light (Q x))
  have card : 0 < G.faces.count Q := by
    obtain ⟨y,t⟩ := pos
    rw [←G.faces.len]
    exact List.length_pos_of_mem ((G.faces.mem Q y).mpr t)
  have circ := dual_closed G.toValid G.darts (fun x => light (Q x))
  have paid : (pad:Int) ∣ pairSum G.darts (fun d => b.drain G.faces d - A.grad u d) r := by
    apply sum_divides
    intro d _
    by_cases cut : A.Cross face Q d
    · exact times_divides _ (Classical.byContradiction fun t => no ⟨d,cut,t⟩)
    · have e : Q (face d) = Q (face (A.rev d)) := Classical.byContradiction cut
      have z : r d = 0 := by simp [r,grad,mirror,End,e]
      simp [z]
  have zero : pairSum G.darts (A.grad u) r = 0 :=
    (pair_flip ..).trans (circ.2 u)
  rw [pair_sub,zero,Int.sub_zero] at paid
  unfold r at paid
  rw [b.drain_sum _ G.toValid.mirror _ _ miss] at paid
  have le := Int.le_of_dvd (by omega) paid
  have small := G.faces.bound Q
  omega

theorem drain_span (large : 2*f < pad) (u : V → Int) :
    (A.mirror face).Spans (fun d => ¬A.Flat pad (b.drain G.faces) u d) := by
  intro P step x y hx
  apply Classical.byContradiction
  intro hy
  have no (d) (cut : A.Cross face P d) (z : ¬A.Flat pad (b.drain G.faces) u d) : False := by
    have az := flat_sym G.toValid (b.drain_anti G.faces) u pad d
    refine cut (propext ⟨step _ z,?_⟩)
    have a := step (A.rev d) (fun p => z (az.mpr p))
    change P (face (A.rev d)) → P (face (A.rev (A.rev d))) at a
    rwa [G.dual] at a
  by_cases hit : P b.root
  · obtain ⟨d,t,k⟩ := drain_cut G b large u (Neg P) (fun ha => ha hit) ⟨y,hy⟩
    exact no d ((neg_cut (A.mirror face) _ _).mp t) k
  · obtain ⟨d,t,k⟩ := drain_cut G b large u P hit ⟨x,hx⟩
    exact no d t k

def Forest (A : Layout V D) (S : D → Prop) := ∃ a : A.Tree, ∀ d, S d → a.on d

def Generic (A : Layout V D) (pad : Nat) (p : D → Int) :=
  A.Anti p ∧ ∀ u : V → Int, A.Forest (A.Flat pad p u)

theorem generic_drain (large : 2*f < pad) : A.Generic pad (b.drain G.faces) := by
  refine ⟨b.drain_anti G.faces,fun u => ?_⟩
  obtain ⟨d,_⟩ := G.regions.full b.root
  obtain ⟨t,_,sub,_⟩ := bfs G.toValid.mirror (drain_span G b large u)
    (fun d => not_congr (flat_sym G.toValid (b.drain_anti G.faces) u pad d)) (face d)
  obtain ⟨a,_,pair⟩ := dual_pair G t (A.vertex d)
  exact ⟨a,fun e h => (pair.cover _).resolve_right (fun p => sub _ p h)⟩

end Planar.QCircuit.Layout
