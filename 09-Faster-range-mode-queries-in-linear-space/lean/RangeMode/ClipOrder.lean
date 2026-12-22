module

public import RangeMode.ClipRank

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

theorem split_sorted {xs : List Nat} {f : Vec} (hf : ∀ i j, i ≤ j → f i ≤ f j)
    (hx : xs.Pairwise (· < ·)) (j : Nat) :
    xs.filter (fun v => decide (f v < j+1)) =
    xs.filter (fun v => decide (f v < j)) ++ xs.filter (fun v => decide (f v = j)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hx
    by_cases he : f x = j
    · have ht : xs.filter (fun v => decide (f v < j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v hv
        have := hf _ _ (Nat.le_of_lt (ha v hv)); simp; omega
      simp only [List.filter_cons,ih hb,ht,he]
      simp
    simp only [List.filter_cons,ih hb]
    by_cases hh : f x < j
    · simp [hh,he,show f x < j+1 by omega]
    simp [hh,he,show ¬ f x < j+1 by omega]

namespace Panel

structure Map (z : Panel) where
  value : Vec
  live : Mask
  sorted : ∀ i j, i ≤ j → value i ≤ value j
  bound : ∀ i, value i < z.H

namespace Map

variable {z : Panel}

def filter (a : z.Map) (S : Mask) : Mask := fun i => a.live i && S (a.value i)
def idAt (a : z.Map) (S : Mask) (i u : Nat) := z.group S (a.value (i*z.p.n+u))
def before (a : z.Map) (S : Mask) (i j : Nat) :=
  (Sift.row z.p.n (a.filter S) i).filter fun u => decide (a.idAt S i u < j)
def take (a : z.Map) (i c : Nat) :=
  Sift.row z.p.n (fun w => a.live w && decide (a.value w ∈ z.keys c)) i

theorem mono (a : z.Map) (S : Mask) (i u v : Nat) (h : u ≤ v) :
    a.idAt S i u ≤ a.idAt S i v := z.mono S (a.sorted _ _ (Nat.add_le_add_left h _))

theorem take_eq (a : z.Map) (S : Mask) (i j : Nat) :
    a.take i (z.encode S j) = (Sift.row z.p.n (a.filter S) i).filter
      (fun u => decide (a.idAt S i u = j)) := by
  rw [take,z.keys_eq,Sift.row,Sift.row,List.filter_filter]
  apply List.filter_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,belongs,a.bound,true_and,filter,idAt]
  grind

theorem step (a : z.Map) (S : Mask) (i j : Nat) :
    a.before S i (j+1) = a.before S i j ++ a.take i (z.encode S j) := by
  rw [before,before,take_eq]
  exact split_sorted (a.mono S i) (Sift.row_range ..).1 j

theorem sorted_before (a : z.Map) (S : Mask) (i j : Nat) :
    Sift.Range z.p.n (a.before S i j) :=
  (Sift.row_range ..).sub (List.filter_sublist ..)

theorem first (a : z.Map) (S : Mask) (i : Nat) :
    a.before S i (a.idAt S i 0) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u _
  have := a.mono S i 0 u (Nat.zero_le _)
  simp [this]

theorem last (a : z.Map) (S : Mask) (i : Nat) :
    a.before S i (a.idAt S i z.p.n + 1) = Sift.row z.p.n (a.filter S) i := by
  apply List.filter_eq_self.mpr
  intro u hu
  exact decide_eq_true (Nat.lt_succ_of_le (a.mono S i u _ (Nat.le_of_lt
    ((Sift.row_range ..).2 u hu))))

end Map

end Panel

end RangeMode.Clip
