module
public import Reach.DrawChord

@[expose] public section

/-! Finishing a split by adding one or two diagonals. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G : Rel V} {s : Rig X} {p : X → V}
variable {i j x y z : X} {a b u v : V}

def pairOf (a b u v : V) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

theorem pair_ink (r : pairOf a b u v) (e : ink s p a b) : ink s p u v := by
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact ink_rev e

theorem pair_rev (r : pairOf a b u v) : pairOf a b v u := r.symm.imp And.symm And.symm

theorem chord_old (i j : X) (a b : V) (e : ink s p u v) :
    ink (chord s i j) (extend p a b) u v := old_ink rfl e

theorem chord_new (s : Rig X) (p : X → V) (i j : X) (a b : V) :
    ink (chord s i j) (extend p a b) a b := new_ink (s:=s) rfl

theorem pendant_old (i : X) (a b : V) (e : ink s p u v) :
    ink (pendant s i) (extend p a b) u v := old_ink rfl e

theorem pendant_new (s : Rig X) (p : X → V) (i : X) (a b : V) :
    ink (pendant s i) (extend p a b) a b := new_ink (s:=s) rfl

theorem grow_live (l : ∀ x, endAt G (p x)) (u : p i = a) (v : p j = b) :
    ∀ x, endAt G (extend p a b x) := by
  rintro (x|(_|_))
  · exact l x
  · exact (show endAt G a from u ▸ l i)
  exact (show endAt G b from v ▸ l j)

theorem close_one [Listed X] (sym : both G) (k : clean G) (l : linked G)
    (m : locates s p) (live : ∀ x, endAt G (p x)) (flat : s.flat)
    (u : p i = a) (v : p j = b) (off : a ≠ b) (face : Orbit s.face i j)
    (need : ∀ x y, G x y → ink s p x y ∨ pairOf a b x y) : Nonempty (Drawing G) := by
  obtain ⟨t,q⟩ := chord_good flat m u v off face
  apply simplify sym k l ⟨.inl i⟩ (chord s i j) (extend p a b) t (grow_live live u v) _ q
  intro x y e
  exact (need _ _ e).elim (chord_old i j a b) (fun f => pair_ink f (chord_new s p i j a b))

theorem close_two [Listed X] (sym : both G) (k : clean G) (l : linked G)
    (m : locates s p) (live : ∀ x, endAt G (p x)) (flat : s.flat)
    (off : p i ≠ p j) (face : Orbit s.face i j)
    (dif : p x ≠ p z) (f : s.face x = y) (g : s.face y = z)
    (sep : y ≠ i ∧ y ≠ j ∧ z ≠ i ∧ z ≠ j)
    (need : ∀ r t, G r t → ink s p r t ∨ pairOf (p i) (p j) r t ∨ pairOf (p x) (p z) r t) :
    Nonempty (Drawing G) := by
  obtain ⟨t,q⟩ := chord_good flat m rfl rfl off face
  let e := extend p (p i) (p j)
  have u : (chord s i j).face (.inl x) = .inl y :=
    (chord_still (f.symm ▸ sep.1) (f.symm ▸ sep.2.1)).trans (congrArg Sum.inl f)
  have v : (chord s i j).face (.inl y) = .inl z :=
    (chord_still (g.symm ▸ sep.2.2.1) (g.symm ▸ sep.2.2.2)).trans (congrArg Sum.inl g)
  have w : Orbit (chord s i j).face (.inl x) (.inl z) := (Path.edge
    (E:=Step (chord s i j).face) u).step v
  refine close_one sym k l t (grow_live live (i:=i) (j:=j) rfl rfl) q
    (show e (.inl x) = p x from rfl) (show e (.inl z) = p z from rfl) dif w ?_
  intro r z h
  rcases need _ _ h with j'|j'|j'
  · exact .inl (chord_old _ _ _ _ j')
  · exact .inl (pair_ink j' (chord_new _ _ _ _ _ _))
  exact .inr j'

end Reach.Wagner
