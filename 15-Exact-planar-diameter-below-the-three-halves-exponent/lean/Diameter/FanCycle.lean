module

public import Diameter.FanPairs

@[expose] public section

namespace Diameter.Fan

open Planar.QCircuit Planar.QFace Planar.Target

variable {V D B F : Type} {A : Layout V D} {face : D → F} {out : F}
  {m b n h f : Nat} {t : Strip D B m}

def point (pos : 0 < m) (i : Nat) : Fin m :=
  if hi : i < m then ⟨i,hi⟩ else ⟨0,pos⟩

theorem point_ok (pos : 0 < m) (i : Nat) (hi : i < m) : (point pos i).val = i := by
  rw [point,dite_eq_left hi]

theorem through (pos : 0 < m) (t : Strip D B m) (A : Layout V D) (i : Nat) (hi : i < m) :
    visit (t.advance A) (.rim ⟨0,pos⟩) i = .rim ⟨i,hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [visit,ih (by omega),Strip.advance]
    exact congrArg Arc.rim (Fin.ext (ite_eq_left hi))

theorem number (pos : 0 < m) (t : Strip D B m) (A : Layout V D) (i : Nat) (hi : i < m) :
    offset (t.advance A) (.rim ⟨0,pos⟩) (.rim (point pos i)) = i := by
  have a : Arc.rim (point pos i) = visit (t.advance A) (.rim ⟨0,pos⟩) i := by
    rw [through pos t A i hi,point,dite_eq_left hi]
  rw [a]
  have b := offset_ok (follows (t.advance A) (.rim ⟨0,pos⟩) i)
  have e := Nat.lt_of_le_of_lt (b.2 _ rfl) hi
  have q := b.1
  rw [through pos t A _ e] at q
  exact congrArg Fin.val (Arc.rim.inj (q.trans (through pos t A _ hi)))

theorem around (t : Strip D B m) (A : Layout V D) (i j : Fin m) :
    Along (t.advance A) (.rim i) (.rim j) := by
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have to (u : Fin m) : Along (t.advance A) (.rim ⟨0,pos⟩) (.rim u) :=
    (through pos t A _ u.isLt) ▸ follows (t.advance A) (.rim ⟨0,pos⟩) u.val
  have one (a b : Fin m) (e : step a = step b) : a = b := by
    rw [←prior_step a,e,prior_step]
  have r : Along step i ⟨0,pos⟩ := by
    apply (Index.fin m).reverse one
    have e (u : Nat) (hu : u < m) : Along step ⟨0,pos⟩ ⟨u,hu⟩ := by
      induction u with
      | zero => exact .refl
      | succ u ih =>
        have z : step (m:=m) ⟨u,by omega⟩ = ⟨u+1,hu⟩ := Fin.ext (ite_eq_left hu)
        exact z ▸ (ih (by omega)).more
    exact e _ i.isLt
  exact (Along.lift (g:=t.advance A) Arc.rim (fun _ => .more .refl) r).trans (to j)

namespace Proper

variable (p : Proper t A face out) (ok : A.Valid face)
include p

def listing (p : Proper t A face out) (ok : A.Valid face) :
    (t.map A).Listing (t.label face out) m where
  first := .rim ⟨0,p.pos⟩
  atD i := .rim (point p.pos i)
  same _ _ := rfl
  later i j lt top := by
    rw [p.next_eq ok,number p.pos _ _ i (by omega),number p.pos _ _ j top]
    exact lt

theorem rim_iff (d : Arc D B m) : t.label face out d = .inl out ↔ ∃ i, d = .rim i := by
  cases d with
  | old d =>
    cases e : t.hit d with
    | none => simp [Strip.label,e,(p.internal _).mp e]
    | some => simp [Strip.label,e]
  | _ => simp [Strip.label]

theorem side_iff (d : Arc D B m) (x : B) :
    t.label face out d = .inr (.inl x) ↔ d = .old (t.edge x) ∨ d = .mid x ∨ d = .up x := by
  cases d with
  | old d =>
    have e := p.key d x
    cases h : t.hit d <;> simp [Strip.label,h,eq_comm] at e ⊢ <;> simp_all [eq_comm]
  | _ => simp [Strip.label]

omit p in
theorem last_iff (d : Arc D B m) (i : Fin m) :
    t.label face out d = .inr (.inr i) ↔ d = .cross i ∨ d = .down i ∨ d = .forward i := by
  cases d with
  | old d => cases h : t.hit d <;> simp [Strip.label,h]
  | _ => simp [Strip.label]

theorem old_iff (d : Arc D B m) {z : F} (ne : z ≠ out) :
    t.label face out d = .inl z ↔ ∃ x, face x = z ∧ d = .old x := by
  cases d with
  | old d =>
    cases h : t.hit d with
    | none => simp [Strip.label,h]
    | some x =>
      have e := (p.rim d).mpr ⟨_,h⟩
      simp [Strip.label,h,e,Ne.symm ne]
  | _ => simp [Strip.label,Ne.symm ne]

end Proper
end Diameter.Fan
