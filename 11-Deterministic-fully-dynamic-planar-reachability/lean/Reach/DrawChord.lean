module
public import Reach.SplitLabel

@[expose] public section

/-! Inserting an edge at specified cofacial corners. We expose
the two new face steps and the unchanged face steps for later use. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {s : Rig X} {p : X → V} {i j x : X} {a b u v : V}

def ends (a b : V) (i : Bool) := if i then b else a
def extend (p : X → V) (a b : V) := Sum.elim p (ends a b)

theorem seed_star (n : a ≠ b) : locates seed (ends a b) := by
  have inj : Inject (ends a b) := by rintro (_|_) (_|_) <;> simp [ends,n,n.symm]
  intro x y
  constructor
  · exact orbit_const (fun _ => rfl)
  intro h; rw [inj h]; exact .nil

theorem extend_live {G : Rel V} (l : ∀ x, endAt G (p x)) (s : both G) (ab : G a b) :
    ∀ x, endAt G (extend p a b x) := by
  rintro (x|(_|_))
  · exact l x
  · exact ⟨_,ab⟩
  exact s.at_right ab

theorem old_ink {d : Rig (X ⊕ Bool)} (t : d.t = (s.union seed).t)
    (e : ink s p u v) : ink d (extend p a b) u v := by
  obtain ⟨x,n,l,r⟩ := e
  exact ⟨.inl x,by rw [t]; exact fun eq => n (Sum.inl.inj eq),l,by rw [t]; exact r⟩

theorem new_ink {d : Rig (X ⊕ Bool)} (t : d.t = (s.union seed).t) :
    ink d (extend p a b) a b := by
  refine ⟨.inr false,?_,rfl,?_⟩
  · rw [t]; exact fun e => Bool.false_ne_true (Sum.inr.inj e.symm)
  rw [t]; rfl

noncomputable def pendant (s : Rig X) (i : X) := s.paste seed i false
noncomputable def chord (s : Rig X) (i j : X) :=
  (pendant s i).rotate (.inl j) (.inr true)

theorem pendant_star [Listed X] (k : locates s p) (l : p i = a) (n : a ≠ b)
    (fresh : ∀ x, p x ≠ b) : locates (pendant s i) (extend p a b) := by
  intro x y
  rw [pendant,star_paste k (seed_star n) l (show ends a b false = a from rfl)]
  cases x <;> cases y <;> simp [extend,ends] <;> grind

theorem chord_good [Listed X] (flat : s.flat) (k : locates s p)
    (l : p i = a) (r : p j = b) (n : a ≠ b) (f : Orbit s.face i j) :
    locates (chord s i j) (extend p a b) ∧ (chord s i j).flat := by
  have all (x z) (e : p x = ends a b z) : p x = a ∨ p x = b := by
    cases z
    · exact .inl e
    exact .inr e
  obtain ⟨d,t⟩ := star_twice k (seed_star n) l (show ends a b false = a from rfl)
    r (show ends a b true = b from rfl) n all
  exact ⟨t,(pendant s i).flat_rotate (s.flat_paste seed flat seed_flat _ _) d
    (s.paste_face seed _ _ f (.edge rfl))⟩

theorem pendant_face (s : Rig X) (i : X) :
    (pendant s i).face (.inr true) = .inl i := trade_right _ _

theorem pendant_still (h : s.face x ≠ i) :
    (pendant s i).face (.inl x) = .inl (s.face x) :=
  trade_else (fun e => h (Sum.inl.inj e)) (by intro e; cases e)

theorem chord_forward (s : Rig X) (i j : X) :
    (chord s i j).face (.inr false) = .inl j := by
  have t : (pendant s i).face (.inr false) = .inr true :=
    trade_else (by intro e; cases e) (by intro e; cases e)
  rw [chord,Rig.rotate_face,turn,t,trade_right]

theorem chord_backward (s : Rig X) (n : i ≠ j) :
    (chord s i j).face (.inr true) = .inl i := by
  rw [chord,Rig.rotate_face,turn,pendant_face,trade_else]
  · intro e; exact n (Sum.inl.inj e)
  intro e; cases e

theorem chord_still (h : s.face x ≠ i) (t : s.face x ≠ j) :
    (chord s i j).face (.inl x) = .inl (s.face x) := by
  rw [chord,Rig.rotate_face,turn,pendant_still h,trade_else]
  · intro e; exact t (Sum.inl.inj e)
  intro e; cases e

end Reach.Wagner
