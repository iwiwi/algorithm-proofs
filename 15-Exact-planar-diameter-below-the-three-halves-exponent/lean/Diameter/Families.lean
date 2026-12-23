module

public import Diameter.Interior

@[expose] public section

namespace Diameter.Carve

open Planar.QCircuit Planar.QPiece

variable {X Y : Type} {G : Layout X Y} {u v w : Patch G} {b : Bool} {k r L : Nat}
  {xs ys : List (Patch G)}

theorem split_separated (room : 7*u.p.h+2 < 2^k) (large : 12 ≤ u.p.load (Decor.mode b)) :
    Separated u (split u b room large).out.1 (split u b room large).out.2 :=
  let c := (u.s.decideCut b room large).out
  Grid.separated (u:=u) (k:=k) (cap:=by omega) (grid u c false (k:=k) (by omega)).out
    (grid u c true (k:=k) (by omega)).out

theorem divide_separated (eq : (divide u b k).out = some (v,w)) :
    Separated u v w := by
  by_cases room : 7*u.p.h+2 < 2^k
  · by_cases big : 12 ≤ u.p.load (Decor.mode b)
    · rw [(divide_eq room big).1] at eq
      have p := split_separated room big
      rw [Option.some.inj eq] at p
      exact p
    cases b
    · change ¬12 ≤ u.p.h at big
      simp [divide,room,Meter.unit,big] at eq
    change ¬12 ≤ u.p.marks at big
    simp [divide,room,u.measure,big] at eq
  simp [divide,room] at eq

theorem step_separated (eq : (step r L k u).out = some (v,w)) :
    Separated u v w := by
  unfold step at eq
  split at eq
  · exact divide_separated (b:=false) (k:=k) eq
  split at eq
  · exact divide_separated (b:=true) (k:=k) eq
  contradiction

/-- Membership, coverage and separation for a family of descendants. -/
structure Family (u : Patch G) (xs : List (Patch G)) : Prop where
  nested : ∀ v ∈ xs, u.Includes v
  inherit_marks : ∀ v ∈ xs, Inherit u v
  vertices : ∀ x, u.inside x → ∃ v ∈ xs, v.inside x
  darts : ∀ y, u.kept y → ∃ v ∈ xs, v.kept y
  separate : xs.Pairwise Meet

theorem Family.single (u : Patch G) : Family u [u] := by
  constructor
  · rintro v h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨fun _ p => p,fun _ p => p⟩
  · intro v h
    obtain rfl := List.mem_singleton.mp h
    exact fun _ _ p => p
  · exact fun _ h => ⟨_,List.mem_singleton_self _,h⟩
  · exact fun _ h => ⟨_,List.mem_singleton_self _,h⟩
  simp

theorem Family.pair (s : Children u v w) (m : Separated u v w) : Family u [v,w] := by
  constructor
  · intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact s.1
    obtain rfl := List.mem_singleton.mp h
    exact s.2.1
  · intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact m.left
    obtain rfl := List.mem_singleton.mp h
    exact m.right
  · intro x h
    rcases s.2.2.2 x h with p|p
    · exact ⟨v,by simp,p⟩
    exact ⟨w,by simp,p⟩
  · intro d h
    rcases s.2.2.1 d h with p|p
    · exact ⟨v,by simp,p⟩
    exact ⟨w,by simp,p⟩
  simp [m.both]

theorem Family.passes (a : Family v xs) (t : u.Includes v) {z} (p : z ∈ xs) :
    u.Includes z :=
  ⟨fun x h => t.1 x ((a.nested z p).1 x h),fun d h => t.2 d ((a.nested z p).2 d h)⟩

theorem Family.pushes (a : Family v xs) (t : Inherit u v) {z} (p : z ∈ xs) :
    Inherit u z :=
  fun x h m => a.inherit_marks z p x h (t x ((a.nested z p).1 x h) m)

theorem Family.cross (a : Family v xs) (b : Family w ys) (t : Meet v w) :
    ∀ q ∈ xs, ∀ p ∈ ys, Meet q p := by
  intro q hq p hp x m n
  have both := t x ((a.nested _ hq).1 x m) ((b.nested _ hp).1 x n)
  exact ⟨a.inherit_marks _ hq x m both.1,b.inherit_marks _ hp x n both.2⟩

theorem Family.join (a : Family v xs) (b : Family w ys) (t : Children u v w)
    (m : Separated u v w) : Family u (xs++ys) := by
  constructor
  · intro z h
    exact (List.mem_append.mp h).elim (a.passes t.1) (b.passes t.2.1)
  · intro z h
    exact (List.mem_append.mp h).elim (a.pushes m.left) (b.pushes m.right)
  · intro x h
    rcases t.2.2.2 x h with l|r
    · obtain ⟨z,p,q⟩ := a.vertices _ l
      exact ⟨_,List.mem_append.mpr (.inl p),q⟩
    obtain ⟨z,p,q⟩ := b.vertices _ r
    exact ⟨_,List.mem_append.mpr (.inr p),q⟩
  · intro x h
    rcases t.2.2.1 x h with l|r
    · obtain ⟨z,p,q⟩ := a.darts _ l
      exact ⟨_,List.mem_append.mpr (.inl p),q⟩
    obtain ⟨z,p,q⟩ := b.darts _ r
    exact ⟨_,List.mem_append.mpr (.inr p),q⟩
  exact List.pairwise_append.mpr ⟨a.separate,b.separate,a.cross b m.both⟩

end Diameter.Carve
