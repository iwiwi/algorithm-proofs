module

public import Diameter.Classes

@[expose] public section

namespace Diameter.Cuts

open Planar.QCircuit Planar.Credit Names Meter

variable {X : Type} {b m n k D : Nat} {c : Cuts b m} {f : X → Fin b → Int}
  {s : Sheet X} {i : Fin m} {I : Index X n}

theorem mass_cover (I : Index X n) (p : X → Bool) (g : X → Nat) {a : Nat}
    (small : ∀ x, g x < a)
    (light : ∀ x, p x → I.count (fun y => g y = g x) ≤ D) :
    (I.list.filter p).length ≤ D*a := by
  classical
  let weight (x : X) (j : Nat) := mark (p x = true ∧ g x = j)
  have cover (xs : List X) : (xs.filter p).length ≤
      total (fun x => total (weight x) (List.range a)) xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.filter_cons,total]
      split
      next yes =>
        have h := dominates (weight x) (List.mem_range.mpr (small x))
        rw [show weight x (g x) = 1 by simp [weight,mark,yes]] at h
        rw [List.length_cons]
        omega
      omega
  apply Nat.le_trans (cover I.list)
  rw [total_swap]
  have e (j) (_ : j ∈ List.range a) : total (fun x => weight x j) I.list ≤ D := by
    by_cases h : ∃ x, p x ∧ g x = j
    · obtain ⟨x,hx,rfl⟩ := h
      apply Nat.le_trans _ (light x hx)
      apply total_le
      intro y _
      unfold weight mark
      split <;> split <;> grind
    rw [total_zero _ _ (by
      intro x _
      exact ite_eq_right (fun t => h ⟨x,t⟩))]
    omega
  simpa using total_bound _ e

/-- At equal endpoint increments, two distinct normalized types must turn.
Hence a rare row with few conflicts also has a rare endpoint increment. -/
theorem rise_count (h : s.Right (c.len i) (row c f i)) (I : Index X n)
    (cap : s.count ≤ 2^k) (x : X) :
    I.count (fun y => c.rise i f y = c.rise i f x) ≤
    (read (freq s I).out (s.code x).tag).out + conflicts I f (c.absolute i) x := by
  classical
  rw [freq_at h I cap,conflicts,←total_add]
  apply total_le
  intro y _
  have fit (e : c.rise i f y = c.rise i f x)
      (ok : ¬(c.absolute i).Turns (diff (lifted f) x y)) :
      SameType (c.absolute i) (lifted f) x y := by
    apply Window.same_endpoint ok
    simp only [Window.endpoint,absolute,lifted_fin]
    exact e
  unfold mark
  split <;> split <;> split <;> grind

theorem light_bound {H : Nat} (h : s.Right (c.len i) (row c f i))
    (range : ∀ x, (c.rise i f x).natAbs ≤ H) (I : Index X n) (D : Nat)
    (cap : s.count ≤ 2^k) (xs : List X) (u : xs.Perm I.list) :
    (xs.filter fun x => !((classify I s (c.len i) D).out x)).length ≤
      (D+D)*(2*H+1) + affected I f D (c.absolute i) := by
  classical
  rw [(u.filter _).length_eq]
  let p (x : X) := decide ((read (freq s I).out (s.code x).tag).out < D ∧
    conflicts I f (c.absolute i) x < D)
  let code (x : X) := (c.rise i f x + (H : Int)).toNat
  have small : (I.list.filter p).length ≤ (D+D)*(2*H+1) := by
    refine mass_cover I _ code (fun x => by have := range x;unfold code;omega) ?_
    intro x test
    obtain ⟨l,r⟩ := of_decide_eq_true test
    have eq : (fun y => code y = code x) = (fun y => c.rise i f y = c.rise i f x) := by
      funext y;apply propext
      have := range x
      have := range y
      unfold code
      omega
    rw [eq]
    exact Nat.le_trans (rise_count h I cap x) (Nat.add_le_add (Nat.le_of_lt l) (Nat.le_of_lt r))
  have single (x : X) (e : (classify I s (c.len i) D).out x = false) (u : p x = false) :
      D ≤ conflicts I f (c.absolute i) x := by
    by_cases ge : D ≤ (read (freq s I).out (s.code x).tag).out
    · apply detected h I D cap
      by_cases no : bad (c.len i) D s (freq s I).out (s.code x).tag = false
      · have := (classify_iff h I D x).mpr ⟨no,ge⟩
        simp [this] at e
      simpa using no
    have : ¬((read (freq s I).out (s.code x).tag).out < D ∧ conflicts I f (c.absolute i) x < D) :=
      of_decide_eq_false u
    omega
  apply Nat.le_trans _ (Nat.add_le_add_right small _)
  unfold affected
  generalize I.list = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total,List.filter_cons,List.filter_cons]
    cases v : (classify I s (c.len i) D).out x <;> cases e : p x
    · have t := single x v e
      simp [mark,t] at *
      omega
    all_goals simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      List.length_cons] <;> omega

theorem packing_bound (c : Cuts b m) (I : Index X n) (f : X → Fin b → Int) (g : Angular f)
    (D : Nat) :
    D*total (fun i => affected I f D (c.absolute i)) (Index.fin m).list ≤ 2*n*n := by
  let xs := (Index.fin m).list.map c.absolute
  have spaced : Spaced xs := by
    rw [Spaced,show xs = _ from rfl,List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have ord : ((Index.fin m).list[i]).val < ((Index.fin m).list[j]).val := by
      simp [Index.list,Index.fin,lt]
    have := c.gap _ _ ord
    have := c.last ((Index.fin m).list[i])
    simp only [absolute]
    omega
  have top (i : Segment) (m : i ∈ xs) : i.hi < b := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact (c.hi x).isLt
  have per (J : Segment) :
      D*affected I f D J ≤ total (conflicts I f J) I.list := by
    rw [affected,←total_scale]
    apply total_le
    intro x _
    unfold mark
    split <;> simp <;> assumption
  have t : D*total (affected I f D) xs ≤ 2*I.list.length*I.list.length := by
    rw [←total_scale]
    apply Nat.le_trans (total_le _ _ _ (fun J _ => per J))
    rw [total_swap]
    apply total_bound
    intro x _
    unfold conflicts
    rw [total_swap]
    exact total_bound I.list (fun y _ => pair_count spaced top (g x y)
      (Nat.lt_of_lt_of_le c.pos c.size))
  rw [I.length] at t
  unfold xs at t
  rw [total_map] at t
  exact t

end Diameter.Cuts
