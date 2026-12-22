module
public import Reach.Controller

@[expose] public section

/-! Work in one live component, with completely new vertex,
edge and face identifiers. The map into the global label pool
needs to be closed under only the selected tree edges. -/
namespace Reach.Patch
open Flux Thirds
variable {V E F Y J : Type} {p : Ends V E} {q : Ends Y J}
    {i : Y → V} {j : J → E} {s : State F E} {w : Nat}

structure Piece (p : Ends V E) (s : State F E) (q : Ends Y J) (i : Y → V) (j : J → E) :
    Prop where
  vertices : Inject i
  labels : Inject j
  ends : ∀ a, p (j a) = relabel q i a
  live : ∀ a, s.live (j a)
  closed : ∀ e, s.tree e → ∀ y, meets p e (i y) → ∃ a, j a = e

def localTree (s : State F E) (j : J → E) : PredV J := fun a => s.tree (j a)

theorem pull {P : PredV E} {Q : PredV J} {k : Nat} (inj : Inject j) (b : Budget P k)
    (map : ∀ a, Q a → P (j a)) : Budget Q k := by
  classical
  by_cases u : Nonempty J
  · obtain ⟨l,n,h⟩ := b
    let inverse := fun e => if r : ∃ a, j a = e then Classical.choose r else Classical.choice u
    have eq (a : J) : inverse (j a) = a := by
      have r : ∃ x, j x = j a := ⟨a,rfl⟩
      exact (dite_eq_left r).trans (inj (Classical.choose_spec r))
    exact ⟨l.map inverse,by simpa using n,fun a t => List.mem_map.mpr ⟨_,h _ (map a t),eq a⟩⟩
  · exact ⟨[],Nat.zero_le _,fun a _ => False.elim (u ⟨a⟩)⟩

theorem extend_bits (inj : Inject i) (a : Signal Y) :
    ∃ b : Signal V, (∀ x, b (i x) = a x) ∧ ∀ v, b v = true → ∃ x, i x = v := by
  classical
  refine ⟨fun v => decide (∃ y, i y = v ∧ a y = true),?_,?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨y,h,t⟩ => inj h ▸ t,fun t => ⟨x,rfl,t⟩⟩
  · intro v h
    obtain ⟨x,r,_⟩ := of_decide_eq_true h
    exact ⟨x,r⟩

namespace Piece
variable (z : Piece p s q i j)
include z

theorem transmit {f : J} {x y : Y} (h : joins q f x y) :
    joins p (j f) (i x) (i y) := by rw [joins,z.ends]; exact joins_map h _

theorem acyclic (m : Managed p w s) : Decrement.Acyclic q (localTree s j) := by
  intro f n r
  have h : Path (links p (Free.remove s.tree (j f))) (i (q f).1) (i (q f).2) := by
    apply r.map i
    rintro _ _ ⟨a,u,k⟩
    exact .edge ⟨_,⟨u.1,fun x => u.2 (z.labels x)⟩,z.transmit k⟩
  apply m.acyclic _ n
  rw [z.ends]
  exact h

theorem follow {e : E} {x : Y} {v : V} (u : s.tree e) (k : joins p e (i x) v) :
    ∃ y, i y = v ∧ links q (localTree s j) x y := by
  have touch : meets p e (i x) := by rcases k with l|l <;> simp [meets,l]
  obtain ⟨b,rfl⟩ := z.closed _ u _ touch
  rcases k with l|l <;> rw [z.ends,relabel,Prod.mk.injEq] at l
  · refine ⟨(q b).2,l.2,b,u,.inl ?_⟩
    rw [← z.vertices l.1]
  · refine ⟨(q b).1,l.1,b,u,.inr ?_⟩
    rw [← z.vertices l.2]

theorem trace {x y : Y} (r : Path (links p s.tree) (i x) (i y)) :
    Path (links q (localTree s j)) x y := by
  have extend {v : V} (b : Path (links p s.tree) (i x) v) :
      ∃ a, i a = v ∧ Path (links q (localTree s j)) x a := by
    induction b with
    | nil => exact ⟨x,rfl,.nil⟩
    | step _ edge ih =>
      obtain ⟨a,rfl,path⟩ := ih
      obtain ⟨_,t,h⟩ := edge
      obtain ⟨c,e,k⟩ := z.follow t h
      exact ⟨c,e,path.step k⟩
  obtain ⟨a,eq,b⟩ := extend r
  exact z.vertices eq ▸ b

theorem spans (m : Managed p w s) (b : J) :
    Path (links q (localTree s j)) (q b).1 (q b).2 := by
  apply z.trace
  have r := m.covers _ (z.live b)
  rw [linked,z.ends] at r
  exact r

end Piece
end Reach.Patch
