module

public import Diameter.Divide.Connected

@[expose] public section

/-!
# The old faces with longer boundary walks
-/

namespace Diameter.Divide

open Planar.QCircuit Planar.Credit Meter

open Planar.Target

variable {V D F : Type} {m : D → Nat} {A : Layout V D} {face : D → F}
  {d : D} {i j : Nat} {n h f k z : Nat}

def label (A : Layout V D) (face : D → F) (m : D → Nat) : Flag m → F
  | .inl d => face d
  | .inr (c,true) => face c.val.1
  | .inr (c,false) => face (A.rev c.val.1)

def backward (A : Layout V D) (d : D) (i : Nat) (b : i ≤ m d) : Flag m :=
  match i with
  | 0 => .inl (A.rot d)
  | j+1 => outward d j b

theorem label_in (A : Layout V D) (face : D → F) (b : i ≤ m d) :
    label A face m (inward d i b) = face d := by cases i <;> rfl

theorem label_back (q : A.Valid face) (b : i ≤ m d) :
    label A face m (backward A d i b) = face (A.rev d) := by
  cases i with
  | zero =>
    have h := q.regions.fixed (A.rev d)
    rw [Layout.next,q.dual] at h
    exact h
  | succ j => rfl

theorem turn (A : Layout V D) (b : i ≤ m d) :
    (edgeMap A m).rot (inward d i b) = backward A d i b := by cases i <;> rfl

theorem forward (A : Layout V D) (b : i < m d) (c : i ≤ m d) :
    (edgeMap A m).next (inward d i c) = inward d (i+1) b := by
  rw [Layout.next,within b]
  rfl

theorem central (A : Layout V D) (m : D → Nat) (d : D) :
    (edgeMap A m).next (atCenter m d) = backward A (A.rev d) _ (Nat.le_refl _) := by
  rw [Layout.next,middle,atCenter,turn]

theorem retreat (A : Layout V D) (b : i < m d) :
    (edgeMap A m).next (outward d i b) = backward A d i (Nat.le_of_lt b) := by
  rw [Layout.next,opposite_out,turn]

theorem stable (q : A.Valid face) (x : Flag m) :
    label A face m ((edgeMap A m).next x) = label A face m x := by
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · rw [label_in]
    rcases Nat.eq_or_lt_of_le b with rfl|l
    · change label A face m ((edgeMap A m).next (atCenter m d)) = _
      rw [central,label_back q,q.dual]
    rw [forward A l,label_in]
  rw [retreat,label_back q]
  rfl

theorem up (A : Layout V D) (b : j ≤ m d) (le : i ≤ j) :
    Along (edgeMap A m).next (inward d i (Nat.le_trans le b)) (inward d j b) := by
  induction le with
  | refl => exact .refl
  | step l ih =>
    rw [← forward A b (Nat.le_of_lt b)]
    exact .more (ih _)

theorem down (A : Layout V D) (b : j ≤ m d) (le : i ≤ j) :
    Along (edgeMap A m).next (backward A d j b) (backward A d i (Nat.le_trans le b)) := by
  induction le with
  | refl => exact .refl
  | step l ih =>
    have s : Along (edgeMap A m).next (backward A d _ b)
        (backward A d _ (Nat.le_of_lt b)) := by
      rw [←retreat A b]
      exact .more .refl
    exact s.trans (ih _)

theorem cross (A : Layout V D) (m : D → Nat) (d : D) :
    Along (edgeMap A m).next (atCenter m d)
      (backward A (A.rev d) _ (Nat.le_refl _)) := by
  rw [←central]
  exact .more .refl

theorem path (A : Layout V D) (m : D → Nat) (d : D) :
    Along (edgeMap A m).next (.inl d) (.inl (A.next d)) :=
  (up A (Nat.le_refl (m d)) (Nat.zero_le _)).trans
    ((cross A m d).trans (down A (Nat.le_refl _) (Nat.zero_le _)))

theorem lift (m : D → Nat) (p : Along A.next d e) :
    Along (edgeMap A m).next (.inl d) (.inl e) :=
  Along.lift Sum.inl (path A m) p

theorem anchor (q : A.Valid face) (x : Flag m) :
    ∃ d, label A face m x = face d ∧ Along (edgeMap A m).next (.inl d) x ∧
      Along (edgeMap A m).next x (.inl d) := by
  rcases splitFlag x with ⟨d,i,b,rfl⟩|⟨d,i,b,rfl⟩
  · refine ⟨d,label_in ..,up A b (Nat.zero_le _),?_⟩
    exact (up A (Nat.le_refl _) b).trans ((cross A m d).trans
      ((down A (Nat.le_refl _) (Nat.zero_le _)).trans (lift m (q.regions.backward d))))
  refine ⟨A.rev d,rfl,?_,?_⟩
  · have t := cross A m (A.rev d)
    rw [q.dual] at t
    exact (up A (Nat.le_refl _) (Nat.zero_le _)).trans
      (t.trans (down A (Nat.le_refl _) (show i+1 ≤ m d from b)))
  have t := lift m (q.regions.backward (A.rev d))
  rw [Layout.next,q.dual] at t
  exact (down A (d:=d) (show i+1 ≤ m d from b) (Nat.zero_le _)).trans t

theorem faces (q : A.Valid face) (m : D → Nat) :
    Orbits (edgeMap A m).next (label A face m) := by
  constructor
  · intro i
    obtain ⟨a,rfl⟩ := q.regions.full i
    exact ⟨.inl a,rfl⟩
  intro x y
  refine ⟨fun e => ?_,Along.invariant (stable q)⟩
  obtain ⟨a,u,_,c⟩ := anchor q x
  obtain ⟨b,v,d,_⟩ := anchor q y
  exact c.trans ((lift m ((q.regions.iff a b).mp (u.symm.trans (e.trans v)))).trans d)

theorem valid (q : A.Valid face) (ok : A.Loopless) (m : D → Nat) :
    (edgeMap A m).Valid (label A face m) :=
  ⟨reverse_twice q,fun x u => different ok m x (congrArg _ u.symm),
    stars q m,faces q m,linked q m⟩

def sphere (S : A.Sphere face n h f) (ok : A.Loopless) (I : Index (Cell m) z) :
    (edgeMap A m).Sphere (label A face m) (n+z) (h+z*2) f :=
  ⟨valid S.toValid ok m,S.vertices.sum I,S.darts.sum (I.times Index.bool),
    S.faces,by have := S.euler;omega⟩

end Diameter.Divide
