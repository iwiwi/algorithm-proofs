module

public import Diameter.Triangle

@[expose] public section

namespace Diameter
namespace Rim

open Planar.QCircuit
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} {col : V → Tint} {out : F}
  (R : Rim A face col out) {a : A.Tree} (b : (A.mirror face).Tree)

def taken (d : D) := d = R.ab ∨ d = R.bc

theorem taken_outer {d} (t : R.taken d) : face d = out := by
  rcases t with rfl | rfl
  · exact R.at_ab
  · exact R.at_bc

theorem only_one (ok : A.Valid face) {d} (t : R.taken d) : ¬R.taken (A.rev d) := by
  have pair (e) (he : R.taken e) :
      (col (A.vertex e) = .a ∧ col (A.End e) = .b) ∨
      (col (A.vertex e) = .b ∧ col (A.End e) = .c) := by
    rcases he with rfl | rfl
    · exact .inl ⟨R.from_ab,R.to_ab⟩
    · exact .inr ⟨R.from_bc,R.to_bc⟩
  intro alt
  have e := pair d t
  have h := pair _ alt
  change (col (A.End d) = .a ∧ col (A.End (A.rev d)) = .b) ∨
    (col (A.End d) = .b ∧ col (A.End (A.rev d)) = .c) at h
  have ends : A.End (A.rev d) = A.vertex d := by rw [Layout.End,ok.dual]
  rw [ends] at h
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [x,y] at h

/-- Oriented unit charge. On a changing edge the two orientations cancel. -/
noncomputable def bill (d : D) : Int :=
  if changes A col d then
    if R.taken d then -1 else if R.taken (A.rev d) then 1 else
    if b.Up d then -1 else 1
  else 0

theorem bill_skew (ok : A.Valid face) (pair : Layout.Pair a b) (used : a.Within R.allowed) :
    Skew A (R.bill b) := by
  intro d
  unfold bill
  rw [changes_flip ok,ok.dual]
  by_cases hit : changes A col d
  · simp only [hit,ite_true]
    by_cases t : R.taken d
    · simp [t, R.only_one ok t]
    by_cases r : R.taken (A.rev d)
    · simp [r,t]
    have bt : b.on d := by
      apply (pair.rest d).mp
      intro keep
      rcases used d keep with no | (ab|ba) | (bc|cb)
      · contradiction
      · exact t (.inl ab)
      · exact r (.inl (by rw [ba,ok.dual]))
      · exact t (.inr bc)
      · exact r (.inr (by rw [cb,ok.dual]))
    have one : b.Up d ∨ b.Up (A.rev d) := bt
    have notBoth : b.Up d → ¬ b.Up (A.rev d) := fun up => b.opposite up
    simp only [r,t,ite_false]
    split <;> split <;> simp_all
  · simp [hit]

theorem bill_out (I : Index D h) (root : b.root = out) :
    around I face (R.bill b) out = -1 := by
  rw [R.sum]
  · have off : ¬b.Up R.ca := fun h => h.1 (R.at_ca.trans root.symm)
    have n : ¬R.taken R.ca := fun t => t.elim (Ne.symm R.diff₂) (Ne.symm R.diff₃)
    have x : R.taken R.ab := .inl rfl
    have y : R.taken R.bc := .inr rfl
    simp [bill,changes,R.from_ab,R.to_ab,R.from_bc,R.to_bc,R.from_ca,R.to_ca,
      off,x,y,n]
  · intro d nc
    simp [bill,nc]

theorem high {d} (other : face d ≠ out) (change : changes A col d) (no : ¬b.Up d) :
    R.bill b d = 1 := by
  have nt : ¬R.taken d := fun t => other (R.taken_outer t)
  simp [bill,change,nt,no]

theorem minimum (d) : -1 ≤ R.bill b d := by
  unfold bill
  repeat' first | split | omega

theorem low_negative {d} (other : face d ≠ out) (negative : R.bill b d < 0) :
    b.Up d ∧ changes A col d := by
  have hit : changes A col d := by
    apply Classical.byContradiction
    intro no
    simp [bill,no] at negative
  exact ⟨Classical.byContradiction fun no => by
    rw [R.high b other hit no] at negative
    omega, hit⟩

theorem neighbor_high {d e : D} (other : face d ≠ out) (same : face e = face d)
    (ne : d ≠ e) (negative : R.bill b d < 0) (change : changes A col e) :
    R.bill b e = 1 := by
  have up := (R.low_negative b other negative).1
  have no : ¬b.Up e := by
    intro u
    apply ne
    exact up.2.symm.trans ((congrArg b.pick same.symm).trans u.2)
  exact R.high b (fun eq => other (same.symm.trans eq)) change no

end Rim
end Diameter
