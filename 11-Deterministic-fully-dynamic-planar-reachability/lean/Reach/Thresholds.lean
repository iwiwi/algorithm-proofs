module
public import Reach.PathTrace

@[expose] public section

/-! Reachability through a linearly comparable set by two bounded distance fields. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable {u v z : V} {P : PredV V}

noncomputable def index (G : Rel V) (u : V) := size (fun x => Path G x u)

theorem index_le [Listed V] (G : Rel V) (u : V) : index G u ≤ pop V := by
  rw [←size_all]
  exact size_mono fun _ _ => trivial

theorem index_exact [Listed V] (q : Path G u v ∨ Path G v u)
    (m : index G u ≤ index G v) : Path G u v := by
  rcases q with q|q
  · exact q
  apply Classical.byContradiction
  intro h
  have g : index G v < index G u :=
    size_lt (fun _ p => p.trans q) ⟨u,.nil,h⟩
  exact Nat.not_lt_of_le m g

noncomputable def slot [Listed V] (P : PredV V) (f : V → Nat) :=
  least (fun i => i = pop V + 1 ∨ ∃ z, P z ∧ f z = i)

variable [Listed V] {f : V → Nat}

theorem slot_le (h : P z) : slot P f ≤ f z :=
  least_le (P:=fun i => i = pop V + 1 ∨ ∃ z, P z ∧ f z = i) (.inr ⟨z,h,rfl⟩)

theorem slot_bound (P : PredV V) (f : V → Nat) : slot P f ≤ pop V + 1 :=
  least_le (P:=fun i => i = pop V + 1 ∨ ∃ z, P z ∧ f z = i) (.inl rfl)

theorem slot_has (q : slot P f ≤ pop V) : ∃ z, P z ∧ f z = slot P f := by
  have k : slot P f = pop V + 1 ∨ ∃ z, P z ∧ f z = slot P f :=
    least_has (P:=fun i => i = pop V + 1 ∨ ∃ z, P z ∧ f z = i) ⟨_,.inl rfl⟩
  exact k.resolve_left (by omega)

noncomputable def down (G : Rel V) (P : PredV V) (u : V) :=
  slot (fun z => P z ∧ Path G u z) (index G)

noncomputable def rise (G : Rel V) (P : PredV V) (v : V) :=
  slot (fun z => P z ∧ Path G z v) (fun z => pop V - index G z)

theorem below (h : hit G P u v) : down G P u + rise G P v ≤ pop V := by
  obtain ⟨z,t,q,j⟩ := h
  have a : down G P u ≤ index G z := slot_le ⟨t,q⟩
  have b : rise G P v ≤ pop V - index G z :=
    slot_le (f:=fun w => pop V - index G w) ⟨t,j⟩
  have := index_le G z
  omega

theorem through (l : linear G P) (k : down G P u + rise G P v ≤ pop V) :
    Path G u v := by
  unfold down rise at k
  obtain ⟨x,⟨a,b⟩,f⟩ := slot_has (Nat.le_of_add_right_le k)
  obtain ⟨y,⟨c,d⟩,g⟩ := slot_has (Nat.le_of_add_left_le k)
  exact b.trans ((index_exact (l x y a c) (by omega)).trans d)

end Reach.Paths
