module
public import Planar.SAnswer
public import Planar.RMove

@[expose] public section

namespace Planar.SCPU
open Cell
open scoped Classical

namespace Choice
variable {A : Type} (p : A → Prop) (w : A → Nat) (d : A)

noncomputable def winner : List A → A
  | [] => d
  | x::xs => if p x ∧ w (winner xs) < w x then x else winner xs

theorem wins (h : p d) (L : List A) :
    let z := winner p w d L
    p z ∧ (z = d ∨ z ∈ L) ∧ w d ≤ w z ∧ ∀ x ∈ L, p x → w x ≤ w z := by
  induction L with
  | nil => simp [winner,h]
  | cons x xs ih =>
    dsimp only at ih ⊢
    rw [winner]
    obtain ⟨a,b,c,e⟩ := ih
    split
    · rename_i t
      refine ⟨t.1,.inr List.mem_cons_self,Nat.le_trans c (Nat.le_of_lt t.2),?_⟩
      intro y m k
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_refl _
      exact Nat.le_trans (e y m k) (Nat.le_of_lt t.2)
    · rename_i t
      refine ⟨a,b.imp_right (List.mem_cons_of_mem _),c,?_⟩
      intro y m k
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_of_not_lt (fun lt => t ⟨k,lt⟩)
      exact e y m k

theorem found {L : List A} (h : ∃ x ∈ L, p x) : L.filter (fun x => decide (p x)) ≠ [] := by
    obtain ⟨x,t,m⟩ := h
    intro e
    exact List.filter_eq_nil_iff.mp e _ t (decide_eq_true m)

noncomputable def first {L : List A} (h : ∃ x ∈ L, p x) :=
  (L.filter (fun x => decide (p x))).head (found p h)

theorem selected {L : List A} (h : ∃ x ∈ L, p x) : first p h ∈ L ∧ p (first p h) := by
  unfold first
  generalize found p h = a
  have t := List.mem_filter.mp (List.head_mem a)
  exact ⟨t.1,of_decide_eq_true t.2⟩

theorem header {L : List A} (h : ∃ x ∈ L, p x) (c : A → Cell) :
    (seq c (L.filter fun x => decide (p x))).head = c (first p h) := by
  unfold first
  generalize found p h = a
  generalize L.filter (fun x => decide (p x)) = l at *
  cases l with
  | nil => contradiction
  | cons => rfl

end Choice

namespace Ctx
open Choice
variable {I : Type} {G : Ctx I} {A : I → Type} {L : ∀ i, List (A i)}
  {e : ∀ i, A i → Nat} {c : ∀ i, A i → Cell}
  {d : ∀ i, A i} {p : ∀ i, A i → Prop} {w : ∀ i, A i → Nat}

theorem select (a : G.Fast (fun i => seq (c i) (L i))) (p : ∀ i, A i → Prop)
    (h : ∀ i, ∃ x ∈ L i, p i x)
    (t : (G.atItem L c).Check (fun j => p j.i j.x)) :
    G.Paid (fun i => c i (first (p i) (h i))) (fun i => (L i).length) :=
  (keepList a (fun i x => decide (p i x)) t.bool).left.same
    (fun i => header (p i) (h i) (c i))

theorem Roster.winner (u : G.Roster e L) (p : ∀ i, A i → Prop)
    (w : ∀ i, A i → Nat) (d : ∀ i, A i)
    (base : G.Idx (fun i => e i (d i))) (b : G.Idx (fun i => w i (d i)))
    (t : (G.atKey e L).Check (fun j => p j.i j.x))
    (l : (G.atKey e L).Idx (fun j => w j.i j.x))
    (f : G.Codes w) :
    G.Paid (fun i => nat (e i (Choice.winner (p i) (w i) (d i) (L i))))
      (fun i => (L i).length) := by
  let z i := Choice.winner (p i) (w i) (d i)
  let v i xs := pair (nat (e i (z i xs))) (nat (w i (z i xs)))
  let k i x := nat (e i x)
  have a : G.Paid (fun i => v i (L i)) (fun i => (L i).length) := by
    apply foldLinear u.list v (base.1.pair b.1)
    let H := G.withTail L k v
    have r := G.tail_access L k v
    have m := G.tail_code L k v
    have y : H.Idx (fun j => w j.i (z j.i j.xs)) :=
      ⟨m.right,(f.pull (u.access.comp r)).count _⟩
    refine (((t.pull r).and (Check.lt y (l.pull r))).cond
      ((u.code.1.pull r).pair (l.1.pull r)) m).same ?_
    intro j
    dsimp only [v,z,id]
    rw [Choice.winner]
    split <;> rfl
  exact a.left

end Ctx
end Planar.SCPU
