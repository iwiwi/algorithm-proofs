module

public import Interval.MedianSplit
public import Interval.DirectMachine

@[expose] public section

/-! Canonical run encoding on the finite comparison axis. No AVL
nodes, scan functions or witness lists in the encoded representation. -/
namespace Interval.Compact
open Retention

abbrev Code := List (Nat × Option Out)

def cuts (g : Mask) (b : Nat) :=
  ((List.range b).filter fun x => decide (g x ≠ g (x+1))).map Nat.succ

def starts (g : Mask) (b : Nat) := 0 :: cuts g b

def encode (g : Mask) (b : Nat) : Code :=
  (starts g b).map fun x => (x,g x)

def read (c : Code) (x : Nat) :=
  c.foldl (fun acc p => if p.1 ≤ x then p.2 else acc) none

variable {g : Mask} {x y b : Nat}

theorem mem_cut : x ∈ cuts g b ↔ 0 < x ∧ x ≤ b ∧ g (x-1) ≠ g x := by
  simp only [cuts,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨h,ne⟩,rfl⟩
    exact ⟨by omega,h,ne⟩
  · rintro ⟨h,le,ne⟩
    exact ⟨x-1,⟨by omega,by rwa [Nat.sub_add_cancel h]⟩,by omega⟩

theorem ordered (g : Mask) (b : Nat) :
    (starts g b).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨fun x h => (mem_cut.mp h).1,?_⟩
  rw [cuts,List.pairwise_map]
  exact (List.pairwise_lt_range.filter _).imp (fun h => Nat.succ_lt_succ h)

theorem within (g : Mask) (b : Nat) : ∀ x ∈ starts g b, x ≤ b := by
  intro x m
  rcases List.mem_cons.mp m with rfl | h
  · omega
  · exact (mem_cut.mp h).2.1

theorem step (g : Mask) (b : Nat) :
    starts g (b+1) = starts g b ++ (if g b = g (b+1) then [] else [b+1]) := by
  by_cases e : g b = g (b+1) <;> simp [starts,cuts,List.range_succ,e]

theorem decode (g : Mask) (h : x ≤ b) : read (encode g b) x = g x := by
  induction b generalizing x with
  | zero =>
    rw [show x = 0 by omega]
    simp [encode,starts,cuts,read]
  | succ b ih =>
    unfold read encode
    rw [step,List.map_append,List.foldl_append]
    split
    next eq =>
      change read (encode g b) x = _
      by_cases le : x ≤ b
      · exact ih le
      rw [show x = b+1 by omega]
      have same : read (encode g b) (b+1) = read (encode g b) b := by
        unfold read encode
        generalize en : starts g b = xs
        have bound : ∀ i ∈ xs, i ≤ b := en ▸ within g b
        suffices ∀ z : Option Out, (xs.map (fun i => (i,g i))).foldl
            (fun acc p => if p.1 ≤ b+1 then p.2 else acc) z =
            (xs.map (fun i => (i,g i))).foldl
            (fun acc p => if p.1 ≤ b then p.2 else acc) z from this _
        clear en
        induction xs with
        | nil => exact fun _ => rfl
        | cons i xs ind =>
          have le := bound _ (List.mem_cons_self ..)
          intro z
          simp only [List.map_cons,List.foldl_cons,ite_eq_left le,ite_eq_left (Nat.le_succ_of_le le)]
          exact ind (fun _ h => bound _ (List.mem_cons_of_mem _ h)) _
      have eqx : x = b+1 := by omega
      subst x
      -- Use induction at the last position of the shorter code.
      rw [same]
      exact (ih (Nat.le_refl _)).trans eq
    next ne =>
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
      split
      · rw [show x = b+1 by omega]
      · exact ih (by omega)

theorem separated (g : Mask) (b : Nat) : Separated g (starts g b) := by
  refine (ordered g b).imp_of_mem ?_
  intro x y _ hy xy
  have d := mem_cut.mp ((List.mem_cons.mp hy).resolve_left (by omega))
  by_cases q : g y = g x
  · exact ⟨y-1,by omega,by omega,by rw [← q]; exact d.2.2⟩
  exact ⟨y,by omega,Nat.le_refl _,q⟩

theorem stretch (le : x ≤ y) (hi : y ≤ b)
    (none : ∀ i ∈ cuts g b, x < i → i ≤ y → False) : g x = g y := by
  induction y with
  | zero => rw [show x = 0 by omega]
  | succ y ih =>
    by_cases s : x = y+1
    · rw [s]
    have same := ih (by omega) (by omega) (fun i h a z => none i h a (by omega))
    by_cases e : g y = g (y+1)
    · exact same.trans e
    · exact False.elim (none (y+1) (mem_cut.mpr ⟨by omega,hi,e⟩) (by omega) (Nat.le_refl _))

theorem alternate (g : Mask) (b : Nat) : alternates g (starts g b) := by
  suffices ∀ xs : List Nat, xs.Pairwise (· < ·) → (∀ x ∈ xs, x ≤ b) →
      (∀ x ∈ xs, x ≠ 0 → x ∈ cuts g b) →
      (∀ x ∈ xs, ∀ i ∈ cuts g b, x < i → i ∈ xs) → alternates g xs from
    this _ (ordered g b) (within g b)
      (fun _ m ne => (List.mem_cons.mp m).resolve_left ne)
      (fun _ _ _ m _ => List.mem_cons_of_mem _ m)
  intro xs
  induction xs with
  | nil => exact fun _ _ _ _ => trivial
  | cons x xs ih =>
    intro ord le sub rest
    obtain ⟨early,tail⟩ := List.pairwise_cons.mp ord
    have next : ∀ i ∈ cuts g b, x < i → i ∈ xs :=
      fun i m lt => (List.mem_cons.mp (rest x (List.mem_cons_self ..) i m lt)).resolve_left (by omega)
    refine ⟨?_,ih tail (fun _ h => le _ (List.mem_cons_of_mem _ h))
      (fun _ h => sub _ (List.mem_cons_of_mem _ h))
      (fun a m i h l => next _ h (Nat.lt_trans (early a m) l))⟩
    intro blank y head also
    obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp head
    have lt := early y (List.mem_cons_self ..)
    have mem := sub y (by simp) (by omega)
    have prop := mem_cut.mp mem
    have z : g x = g (y-1) := by
      apply stretch (b := b) (by omega) (by omega)
      intro i m a c
      have h := (List.mem_cons.mp (next i m a)).resolve_left (by omega)
      have := (List.pairwise_cons.mp tail).1 i h
      omega
    exact prop.2.2 (z.symm.trans (blank.trans also.symm))

end Interval.Compact
