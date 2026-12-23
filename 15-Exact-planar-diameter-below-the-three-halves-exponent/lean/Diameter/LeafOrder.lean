module

public import Diameter.Attach

@[expose] public section

namespace Diameter.Attach

open Planar.QCircuit Planar.Target Planar.QFace

variable {V D F : Type} {n h f m : Nat} {A : Layout V D} {face : D → F}
  {L : A.Listing face m} {p : D → Option (Fin m)} {g : Fin m → D}

def select (L : A.Listing face m) (i : Fin m) := L.atD i.val

theorem injective (L : A.Listing face m) {i j : Fin m}
    (eq : select L i = select L j) : i = j := by
  have same := congrArg (offset A.next L.first) eq
  unfold select at same
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt
    (fun lt => Nat.ne_of_lt (L.later _ _ lt i.isLt) same.symm))
    (Nat.le_of_not_gt (fun lt => Nat.ne_of_lt (L.later _ _ lt j.isLt) same))

noncomputable def rank (A : Layout V D) (p : D → Option (Fin m)) (g : Fin m → D)
    (c : D) := offset (extend A p g).next (prior p c)

theorem step (S : A.Sphere face n h f) (ok : Corner p g) {c : D} {d : Dart D m}
    (eq : face c = sector face g d) (ne : (extend A p g).next d ≠ prior p c) :
    rank A p g c ((extend A p g).next d) = rank A p g c d + 1 :=
  offset_next (sphere S ok).darts (sphere S ok).regions ((sector_prior ok _ c).trans eq) ne

theorem lt_tip (S : A.Sphere face n h f) (ok : Corner p g) {c : D} (i : Fin m)
    (eq : face c = face (g i)) :
    rank A p g c (.inl (g i)) = rank A p g c (tip i)+1 ∧
    rank A p g c (tip i) = rank A p g c (prior p (g i))+1 := by
  have a := (ok _ i).mpr rfl
  have u : prior p (g i) = edge i := by simp [prior,a]
  constructor
  · apply step S ok (d:=tip i) eq
    intro e
    change Sum.inl (g i) = prior p c at e
    have : g i = c := (congrArg (origin g) e).trans (origin_prior ok _)
    subst c
    rw [u] at e
    contradiction
  rw [u]
  apply step S ok (d:=edge i) eq
  change tip i ≠ prior p c
  simp [tip,prior]
  split <;> simp [edge]

theorem prior_le (S : A.Sphere face n h f) (ok : Corner p g) {c d : D}
    (eq : face c = face d) : rank A p g c (prior p d) ≤ rank A p g c (.inl d) := by
  cases u : p d with
  | none => simp [prior,u]
  | some i =>
    obtain rfl := (ok _ i).mp u
    obtain ⟨a,b⟩ := lt_tip S ok i eq
    omega

theorem compare (S : A.Sphere face n h f) (ok : Corner p g) {c d e : D}
    (hd : Along A.next c d) (he : Along A.next c e)
    (lt : offset A.next c d < offset A.next c e) :
    rank A p g c (.inl d) < rank A p g c (.inl e) := by
  let u := offset A.next c d
  suffices v : ∀ j, u ≤ j → j ≤ offset A.next c e →
      rank A p g c (.inl d)+(j-u) ≤ rank A p g c (.inl (visit A.next c j)) by
    have endAt := v _ (Nat.le_of_lt lt) (Nat.le_refl _)
    rw [(offset_ok he).1] at endAt
    unfold u at endAt
    omega
  intro j lo hi
  induction j with
  | zero =>
    have r : 0 = offset A.next c d := by unfold u at lo; omega
    have eq : visit A.next c 0 = d := r.symm ▸ (offset_ok hd).1
    simp [eq]
  | succ j ih =>
    by_cases eq : u = j+1
    · have z : visit A.next c (j+1) = d := eq ▸ (offset_ok hd).1
      simp [z,eq]
    have p₀ := ih (by omega) (by omega)
    have b := prior_le S ok ((S.regions.iff _ _).mpr (follows A.next c (j+1)))
    have a : rank A p g c (prior p (visit A.next c (j+1))) =
        rank A p g c (.inl (visit A.next c j))+1 := by
      apply step S ok (d:=.inl (visit A.next c j)) ((S.regions.iff _ _).mpr (follows ..))
      intro e'
      change prior p (visit A.next c (j+1)) = prior p c at e'
      have no := congrArg (origin g) e'
      rw [origin_prior ok,origin_prior ok] at no
      exact offset_ne he (Nat.zero_lt_succ j) hi no.symm
    omega

def atTip (L : A.Listing face m) (i : Nat) : Dart D m :=
  if h : i < m then tip ⟨i,h⟩ else .inl L.first

def listing (S : A.Sphere face n h f) (ok : Corner p (select L)) :
    (extend A p (select L)).Listing (sector face (select L)) m where
  first := prior p L.first
  atD := atTip L
  same i hi := by
    rw [sector_prior ok,atTip,dite_eq_left hi]
    exact L.same i hi
  later i j lt hi := by
    have low : i < m := Nat.lt_trans lt hi
    have c := compare S ok (L.along S.toValid low) (L.along S.toValid hi) (L.later _ _ lt hi)
    have u := (lt_tip S ok (c:=L.first) ⟨i,low⟩ (L.same i low)).1
    have v := (lt_tip S ok (c:=L.first) ⟨j,hi⟩ (L.same j hi)).1
    rw [atTip,dite_eq_left low,atTip,dite_eq_left hi]
    unfold rank at u v c
    simp only [select] at u v c ⊢
    omega

theorem listing_point (S : A.Sphere face n h f) (ok : Corner p (select L)) (i : Fin m) :
    (listing S ok).point i.val = Sum.inr i := by
  simp [Layout.Listing.point,listing,atTip,tip,extend]

end Diameter.Attach
