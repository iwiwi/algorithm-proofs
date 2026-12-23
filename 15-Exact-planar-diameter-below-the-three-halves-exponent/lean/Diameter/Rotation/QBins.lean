module

public import Diameter.Rotation.QMass

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Index
open Planar.Credit
open scoped Classical

variable {V U : Type} {n m c k j : Nat}
  (I : Index V n) (w : V → Nat) {P : V → Prop} {Q : U → V → Prop}

theorem bins (xs : List U) (hit : ∀ x, P x → ∃ u ∈ xs, Q u x) :
    I.mass w P ≤ total (fun u => I.mass w (Q u)) xs := by
  unfold mass
  rw [total_swap xs I.list (fun u x => if Q u x then w x else 0)]
  apply total_le
  intro x _
  by_cases h : P x
  · obtain ⟨u,m,g⟩ := hit x h
    have t := dominates (fun u => if Q u x then w x else 0) m
    simpa only [g,h,↓reduceIte] using t
  · simp [h]

theorem bins_size (xs : List U) (hit : ∀ x, P x → ∃ u ∈ xs, Q u x)
    (small : ∀ u ∈ xs, I.count (Q u) ≤ c) : I.count P ≤ c * xs.length :=
  Nat.le_trans (I.bins (fun _ => 1) xs hit) (total_bound _ small)

theorem disjoint (xs : List U) (unique : xs.Nodup) (one : ∀ x u v, Q u x → Q v x → u = v) :
    total (fun u => I.mass w (Q u)) xs ≤ I.weight w := by
  unfold mass weight
  rw [total_swap xs I.list (fun u x => if Q u x then w x else 0)]
  apply total_le
  intro x _
  exact total_pick _ unique (fun _ => w x) (P:=fun u => Q u x) (one x)
    (fun _ _ => Nat.le_refl _)

theorem average (xs : List U) (unique : xs.Nodup)
    (one : ∀ x u v, Q u x → Q v x → u = v) (enough : n < (c+1)*xs.length) :
    ∃ u ∈ xs, I.count (Q u) ≤ c := by
  apply Classical.byContradiction
  intro no
  have big : ∀ u ∈ xs, c+1 ≤ I.count (Q u) :=
    fun u m => Nat.lt_of_not_le (fun small => no ⟨u,m,small⟩)
  have hi := I.disjoint (fun _ => 1) xs unique one
  have lo := total_le xs _ _ big
  rw [total_const] at lo
  rw [weight,total_const,Nat.one_mul,I.length] at hi
  exact Nat.not_le_of_lt enough (Nat.le_trans lo hi)

theorem cheap {R : Nat → V → Prop} (one : ∀ x u v, R u x → R v x → u = v)
    (k : Nat) (pos : 0 < m) (size : n ≤ m*m) :
    ∃ i, k ≤ i ∧ i < k+m ∧ I.count (R i) ≤ m := by
  have d : (List.range m).Nodup := List.nodup_range
  obtain ⟨i,l,t⟩ := I.average (Q:=fun u => R (k+u)) (c:=m) _ d
    (fun x u v p q => Nat.add_left_cancel (one x _ _ p q))
    (by rw [List.length_range,Nat.add_mul]; omega)
  have := List.mem_range.mp l
  exact ⟨k+i,by omega,by omega,t⟩

theorem range {R : Nat → V → Prop} {i : Nat}
    (hit : ∀ x, P x → ∃ u, i < u ∧ u ≤ j ∧ R u x)
    (small : ∀ u, I.count (R u) ≤ c) :
    I.count P ≤ c*(j-i) := by
  have h : ∀ x, P x → ∃ u ∈ List.range (j-i), R (i+1+u) x := by
    intro x hx
    obtain ⟨u,l,r,e⟩ := hit _ hx
    exact ⟨u-(i+1),List.mem_range.mpr (by omega),by rwa [show i+1+(u-(i+1))=u by omega]⟩
  simpa only [List.length_range] using I.bins_size (Q:=fun u => R (i+1+u)) _
    h (fun _ _ => small _)

end Planar.QCircuit.Index
