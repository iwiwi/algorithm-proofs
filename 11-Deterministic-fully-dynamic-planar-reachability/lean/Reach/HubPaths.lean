module
public import Reach.HubLiteral

@[expose] public section

/-! Symmetry and complementary paths in consistent systems of parity equations. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
variable {G H : Wiring} {a b c : Lit} {s : Nat → Bool} {l r : Bool}
variable {L M N : List Nat} {T : Tree Bool}

theorem trace (p : Path (link (wire G H)) (bit a) y) :
    ∃ b, bit b = y ∧ Path (rule2 G H) a b := by
  induction p with
  | nil => exact ⟨_,rfl,.nil⟩
  | step _ e ih =>
    obtain ⟨b,rfl,h⟩ := ih
    obtain ⟨u,v,w,k,r⟩ := (wire_link ..).mp e
    cases bit_inj w
    exact ⟨_,k,h.step r⟩

def address (a : Lit) := slot (bit a)

theorem connected :
    Path (Wave.arc (graph (wire G H))) (address a) (address b) ↔ Path (rule2 G H) a b := by
  rw [address,address,link_walk]
  constructor
  · intro p
    obtain ⟨z,h,t⟩ := trace p
    rwa [←bit_inj h]
  intro p
  induction p with
  | nil => exact .nil
  | step _ e ih => exact ih.step ((wire_link ..).mpr ⟨_,_,rfl,rfl,e⟩)

theorem symmetric (p : Path (rule2 G H) a b) : Path (rule2 G H) b a := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact (Path.edge (E:=rule2 G H) (Or.symm e)).trans ih

theorem dual (p : Path (rule2 G H) a b) : Path (rule2 G H) (flip a) (flip b) := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact ih.step (by simpa [rule2,rule,flip] using e)

def Sat (G H : Wiring) (s : Nat → Bool) :=
  (∀ x y, link G x y → s x = s y) ∧ (∀ x y, link H x y → s x ≠ s y)

def val (s : Nat → Bool) (a : Lit) := s a.1 = a.2

theorem Sat.rule_ok (q : Sat G H s) (p : rule G H a b) : val s a ↔ val s b := by
  rcases p with ⟨e,h⟩|⟨e,h⟩
  · simp [val,e,q.1 _ _ h]
  have := q.2 _ _ h
  unfold val; cases k : a.2 <;> cases m : s a.1 <;> grind

theorem Sat.propagate (q : Sat G H s) (p : Path (rule2 G H) a b) : val s a ↔ val s b := by
  induction p with
  | nil => exact Iff.rfl
  | step _ e ih => exact ih.trans (e.elim q.rule_ok (fun k => (q.rule_ok k).symm))

theorem Sat.no_twin (q : Sat G H s) (a : Lit) : ¬ Path (rule2 G H) a (flip a) := by
  intro p
  have h := q.propagate p
  simp [val,flip] at h
  cases k : a.2 <;> simp [k] at h

end Reach.Hub
