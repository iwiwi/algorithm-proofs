module

public import RangeMode.AgStream

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Sift

theorem fill_mag (p : Format) (n : Nat) (xs : List Nat) (h : xs.length ≤ (n+1)*p.a) :
    let z := Acc.fill p n xs
    z.last < p.size ∧ z.full.length ≤ n ∧ ∀ i∈z.full, i<p.size := by
  induction n generalizing xs with
  | zero =>
    rw [Nat.one_mul] at h
    exact ⟨Format.code_lt h,Nat.le_refl _,by simp [Acc.fill]⟩
  | succ n ih =>
    simp only [Acc.fill]
    split
    · rename_i hh
      exact ⟨Format.code_lt (Nat.le_of_lt hh),Nat.zero_le _,by simp⟩
    have hi := ih (xs.drop p.a) (by
      rw [List.length_drop]; rw [Nat.succ_mul] at h; omega)
    simp only [List.length_cons,List.mem_cons]
    refine ⟨hi.1,Nat.succ_le_succ hi.2.1,?_⟩
    rintro i (rfl|he)
    · exact Format.code_lt (by rw [List.length_take]; exact Nat.min_le_left _ _)
    exact hi.2.2 i he

theorem sift_table {z : Pass} {w : Nat} (he : z.q.size < 2^w) (hw : 2 < 2^w) :
    Fine.Bounded w z.cells z.table := by
  apply array; intro s _
  apply array; intro b hb
  apply array; intro c hc
  apply array; intro A _
  apply array; intro B _
  let xs := z.merged s b c A B
  have hx : xs.length ≤ (2+1)*z.q.a := by
    have hv : (z.keep c A B).length ≤ z.p.a := by
      simp only [Pass.keep,List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Format.len_le hc)
    simp only [xs,Pass.merged,List.length_append,Format.read_len,Sift.lift,List.length_map]
    have := z.room; have := Format.len_le hb; omega
  have hm := fill_mag z.q 2 xs hx
  apply restrict
  apply wide_cat
  · exact fun _ => nat_word (Nat.lt_trans hm.1 he)
  exact record (Nat.lt_of_le_of_lt hm.2.1 hw) (fun i hi => Nat.lt_trans (hm.2.2 _ hi) he)

theorem elem_le (p : Format) (v i : Nat) : p.elem v i < 3*p.n := by
  have ht := Nat.mul_le_mul_right p.base (Contour.selectVal_bound p.t (v/p.low%p.masks) i)
  have hp : p.base ≤ p.t*p.base := Nat.le_mul_of_pos_left _ p.ht
  have hl : lane p.base (v%p.low) i < p.base := Nat.mod_lt _ p.hb
  rw [Nat.mul_assoc] at ht
  unfold Format.elem Format.n; omega

theorem sift_finish {p : Format} {w : Nat} (hn : 3*p.n < 2^w) (ha : p.a < 2^w) :
    Fine.Bounded w p.cells p.table := by
  apply array; intro c hc
  apply restrict
  apply record
  · rw [Format.read_len]; exact Nat.lt_of_le_of_lt (Format.len_le hc) ha
  simp only [Format.read,List.mem_map]
  rintro i ⟨j,_,rfl⟩
  exact Nat.lt_trans (elem_le _ _ _) hn

end RangeMode.AG
