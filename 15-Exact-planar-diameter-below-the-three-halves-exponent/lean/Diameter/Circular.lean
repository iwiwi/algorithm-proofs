module

public import Diameter.StarOrder

@[expose] public section

namespace Diameter.PathOrder
open Planar.QCircuit Planar.Target Planar.QFace

/-- Strict circular order, using any one linearization of a cycle. -/
def cyc (a b c : Nat) :=
  a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

instance (a b c) : Decidable (cyc a b c) := by unfold cyc; infer_instance

theorem cyc_rot {a b c : Nat} : cyc a b c ↔ cyc b c a := by unfold cyc; omega

theorem cyc_not {a b c : Nat} (p : cyc a b c) : ¬cyc a c b := by unfold cyc at *; omega

theorem cyc_swap {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cyc a b c ∨ cyc a c b := by unfold cyc; omega

theorem cyc_iff {a b c x y z : Nat} (ab : a < b ↔ x < y)
    (bc : b < c ↔ y < z) (ca : c < a ↔ z < x) :
    cyc a b c ↔ cyc x y z := by rw [cyc,cyc,ab,bc,ca]

variable {D F : Type} {g : D → D} {p : D → F} {a b c s : D}

theorem offset_gap (a' : Along g s a) (b' : Along g s b) (ab : Along g a b)
    (le : offset g s a ≤ offset g s b) :
    offset g s a + offset g a b = offset g s b := by
  have x := (offset_ok b').2 (offset g s a + offset g a b)
    (by rw [plus,(offset_ok a').1,(offset_ok ab).1])
  have y := (offset_ok ab).2 (offset g s b - offset g s a) (by
    have u := plus g s (offset g s a) (offset g s b - offset g s a)
    rw [Nat.add_sub_of_le le,(offset_ok b').1,(offset_ok a').1] at u
    exact u.symm)
  omega

theorem offset_turn (o : Orbits g p) (ab : p a = p b) (ac : p a = p c) (ne : a ≠ b)
    (lt : offset g a b < offset g a c) : offset g b c < offset g b a := by
  have a' := (o.iff _ _).mp ab
  have b' := (o.iff _ _).mp ac
  have c' := (o.iff _ _).mp (ab.symm.trans ac)
  have d' := (o.iff _ _).mp ab.symm
  have eq := offset_gap a' b' c' (Nat.le_of_lt lt)
  have pos : offset g a b ≠ 0 := by
    intro z
    have := (offset_ok a').1
    rw [z] at this
    exact ne this
  apply Nat.lt_of_not_ge
  intro le
  have bad := offset_ne b' (show 0 < offset g a b+offset g b a by omega)
    (by omega)
  rw [plus,(offset_ok a').1,(offset_ok d').1] at bad
  exact bad rfl

theorem offset_order (o : Orbits g p) (x : p s = p a) (y : p s = p b) (z : p s = p c)
    (ab : offset g s a < offset g s b) (bc : offset g s b < offset g s c) :
    offset g a b < offset g a c := by
  have a' := (o.iff _ _).mp x
  have b' := (o.iff _ _).mp y
  have c' := (o.iff _ _).mp z
  have := offset_gap a' b' ((o.iff _ _).mp (x.symm.trans y)) (by omega)
  have := offset_gap a' c' ((o.iff _ _).mp (x.symm.trans z)) (by omega)
  omega

theorem offset_forward (o : Orbits g p) (x : p s = p a) (y : p s = p b) (z : p s = p c)
    (pos : cyc (offset g s a) (offset g s b) (offset g s c)) :
    offset g a b < offset g a c := by
  rcases pos with ⟨ab,bc⟩|⟨bc,ca⟩|⟨ca,ab⟩
  · exact offset_order o x y z ab bc
  · have first := offset_order o y z x bc ca
    have second := offset_turn o (y.symm.trans z) (y.symm.trans x)
      (fun e => by rw [e] at bc; omega) first
    exact offset_turn o (z.symm.trans x) (z.symm.trans y)
      (fun e => by rw [e] at ca; omega) second
  exact offset_turn o (z.symm.trans x) (z.symm.trans y)
    (fun e => by rw [e] at ca; omega) (offset_order o z x y ca ab)

theorem offset_cyc (o : Orbits g p) (x : p s = p a) (y : p s = p b) (z : p s = p c)
    (ne : a ≠ b) :
    cyc (offset g s a) (offset g s b) (offset g s c) ↔ offset g a b < offset g a c := by
  refine ⟨offset_forward o x y z,fun lt => ?_⟩
  have ab : offset g s a ≠ offset g s b := fun e =>
    ne (offset_inj ((o.iff _ _).mp x) ((o.iff _ _).mp y) e)
  have ac : offset g s a ≠ offset g s c := by
    intro e
    have same := offset_inj ((o.iff _ _).mp x) ((o.iff _ _).mp z) e
    rw [←same,offset_start] at lt
    omega
  have bc : offset g s b ≠ offset g s c := by
    intro e
    have same := offset_inj ((o.iff _ _).mp y) ((o.iff _ _).mp z) e
    rw [same] at lt
    omega
  exact (cyc_swap ab ac bc).resolve_right (fun p => (Nat.not_lt_of_ge
    (Nat.le_of_lt lt)) (offset_forward o x z y p))

end Diameter.PathOrder
