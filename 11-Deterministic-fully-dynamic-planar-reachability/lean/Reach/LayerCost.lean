module
public import Reach.PathSeparator

@[expose] public section

/-! Alternating walks and least labels. Switches are free for the secondary length. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

def plain (G : Rel V) := fun x y => x ≠ y ∧ (G x y ∨ G y x)

theorem plain_sym (G : Rel V) : both (plain G) := fun _ _ t => ⟨t.1.symm,t.2.symm⟩
theorem plain_simple (G : Rel V) : clean (plain G) := fun _ t => t.1 rfl

theorem least_hit {P : PredV Nat} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  obtain ⟨n,u⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i < n ∧ P i
    · obtain ⟨i,l,w⟩ := b
      exact ih i l w
    exact ⟨n,u,fun i w => Nat.le_of_not_lt (fun t => b ⟨i,t,w⟩)⟩

noncomputable def least (P : PredV Nat) : Nat :=
  open Classical in if h : ∃ n, P n then Classical.choose (least_hit h) else 0

theorem least_has {P : PredV Nat} (h : ∃ n, P n) : P (least P) := by
  rw [least,dite_eq_left h]; exact (Classical.choose_spec (least_hit h)).1

theorem least_le {P : PredV Nat} {n} (h : P n) : least P ≤ n := by
  have k : ∃ i, P i := ⟨n,h⟩
  rw [least,dite_eq_left k]; exact (Classical.choose_spec (least_hit k)).2 _ h

def direction (G : Rel V) (n : Nat) (u v : V) := if n % 2 = 0 then G u v else G v u

theorem reverse_direction (G : Rel V) (n : Nat) (u v : V) :
    direction G (n+1) u v ↔ direction G n v u := by
  unfold direction; split <;> split <;> first | exact Iff.rfl | omega

inductive Turn (G : Rel V) (r : V) : Nat → Nat → V → Prop
  | start : Turn G r 0 0 r
  | bump {i l : Nat} {u : V} : Turn G r i l u → Turn G r (i+1) l u
  | step {i l : Nat} {u v : V} : Turn G r i l u → direction G i u v → Turn G r i (l+1) v

variable {u v : V} {n k : Nat}

theorem Turn.add (q : Turn G r n k u) (e : plain G u v) : ∃ i j, Turn G r i j v := by
  have m : direction G n u v ∨ direction G n v u := by
    unfold direction; split
    · exact e.2
    exact e.2.symm
  rcases m with m|m
  · exact ⟨_,_,q.step m⟩
  exact ⟨_,_,q.bump.step ((reverse_direction _ _ _ _).mpr m)⟩

theorem Turn.visit (p : Path (plain G) r v) : ∃ i j, Turn G r i j v := by
  induction p with
  | nil => exact ⟨_,_,.start⟩
  | step _ e ih =>
    obtain ⟨_,_,h⟩ := ih
    exact h.add e

theorem Turn.move (q : Turn G r n k u) (h : Path (direction G n) u v) :
    ∃ j, Turn G r n j v := by
  induction h with
  | nil => exact ⟨_,q⟩
  | step _ e ih =>
    obtain ⟨_,p⟩ := ih; exact ⟨_,p.step e⟩

noncomputable def level (G : Rel V) (r v : V) :=
  least fun i => ∃ j, Turn G r i j v

noncomputable def steps (G : Rel V) (r v : V) :=
  least fun j => Turn G r (level G r v) j v

theorem optimum (p : Path (plain G) r v) : Turn G r (level G r v) (steps G r v) v :=
  least_has (least_has (P:=fun i => ∃ j, Turn G r i j v) (Turn.visit p))

theorem at_most (q : Turn G r n k v) : level G r v ≤ n :=
  least_le (P:=fun i => ∃ j, Turn G r i j v) ⟨_,q⟩

theorem move_level (q : Turn G r n k u) (h : Path G u v ∨ Path G v u) :
    level G r v ≤ n + 1 := by
  have w : Path (direction G n) u v ∨ Path (direction G (n+1)) u v := by
    have rev (a : Nat) (e : a % 2 ≠ 0) (p : Path G v u) : Path (direction G a) u v := by
      have b : Path (fun x y => G y x) u v := by
        clear q h
        induction p with
        | nil => exact .nil
        | step _ e ih => exact (Path.edge (E:=fun x y => G y x) e).trans ih
      exact b.expand (fun _ _ t => .edge (by simpa only [direction,ite_eq_right e] using t))
    have good (a : Nat) (e : a % 2 = 0) (p : Path G u v) : Path (direction G a) u v :=
      p.expand (fun _ _ t => .edge (by simpa only [direction,ite_eq_left e] using t))
    by_cases m : n % 2 = 0
    · exact h.imp (good n m) (rev _ (by omega))
    exact h.symm.imp (rev _ m) (good _ (by omega))
  rcases w with w|w
  · obtain ⟨_,t⟩ := q.move w
    exact Nat.le_succ_of_le (at_most t)
  obtain ⟨_,t⟩ := q.bump.move w
  exact at_most t

end Reach.Paths
