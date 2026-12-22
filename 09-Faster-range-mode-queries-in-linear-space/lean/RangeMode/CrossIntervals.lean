module

public import RangeMode.CrossOrder

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Spec

def lo (s : Spec) (i : Nat) := i/s.w*s.w
def hi (s : Spec) (i : Nat) := (i/s.w+1)*s.w
def cut (s : Spec) (A : List Nat) (i j : Nat) := slice A (i*s.B) (j*s.B)
def portion (s : Spec) (A : List Nat) (g : Nat) := s.cut A (g*s.w) ((g+1)*s.w)
def prefixAt (s : Spec) (A : List Nat) (i : Nat) := mult A (A.take (i*s.B))
def arm (s : Spec) (A : List Nat) (g k : Nat) : Point :=
  let X := s.portion A g
  ⟨k,value A k,s.prefixAt A (g*s.w) k,decide (s.U < mult A X k)⟩
def data (s : Spec) (A : List Nat) (g : Nat) : Batch :=
  let label := index A (s.portion A g)
  ⟨s.arm A g ∘ label,fun u => s.prefixAt A (pair s.w g u) ∘ label⟩
def rowsOf (s : Spec) (A : List Nat) : Rows := fun i => s.extract (s.data A (i/s.w)) (i%s.w)
def localId (s : Spec) (A : List Nat) (i : Nat) := index A (s.portion A (i/s.w))

theorem cuts (s : Spec) (i : Nat) : s.lo i ≤ i ∧ i < s.hi i :=
  ⟨Nat.div_mul_le_self _ _,by
    have := Nat.mod_lt i s.hw
    have := Nat.div_add_mod' i s.w
    rw [hi,Nat.succ_mul]; omega⟩

theorem portion_le (s : Spec) (A : List Nat) (g : Nat) : (s.portion A g).length ≤ s.m := by
  unfold portion cut slice
  rw [List.length_take,Nat.succ_mul g,Nat.add_mul,Nat.add_sub_cancel_left,Nat.mul_comm s.w]
  exact Nat.min_le_left _ _

theorem prefix_diff (s : Spec) (A : List Nat) {i j : Nat} (hij : i ≤ j) (k : Nat) :
    s.prefixAt A j k = s.prefixAt A i k + mult A (s.cut A i j) k :=
  entry_diff (keys A) _ _ (Nat.mul_le_mul_right s.B hij)

theorem prefix_mono (s : Spec) (A : List Nat) {i j : Nat} (hij : i ≤ j) (k : Nat) :
    s.prefixAt A i k ≤ s.prefixAt A j k := by
  rw [s.prefix_diff A hij]; exact Nat.le_add_right _ _

theorem prefix_end (s : Spec) (A : List Nat) (g k : Nat) :
    s.prefixAt A ((g+1)*s.w) k =
      s.prefixAt A (g*s.w) k + mult A (s.portion A g) k :=
  s.prefix_diff A (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

theorem heated_le (s : Spec) (A : List Nat) (g : Nat) :
    s.w*s.w*countHot s.m (s.data A g).heads ≤ s.B := by
  apply Nat.le_of_mul_le_mul_left _ s.hw
  rw [← Nat.mul_assoc s.w (s.w*s.w),Nat.mul_comm s.w s.B]
  apply Nat.le_trans _ (Nat.le_trans (submass A (s.portion A g) s.m) (s.portion_le A g))
  rw [countHot,← total_scale]
  apply total_le; intro k _
  let d := mult A (s.portion A g) (index A (s.portion A g) k)
  change s.U * bit (decide (s.U < d)) ≤ d
  unfold bit
  simp only [decide_eq_true_eq]
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem isSafe (s : Spec) (A : List Nat) (g : Nat) : s.Safe (s.data A g) := by
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos s.hw s.hw)) (s.heated_le A g),?_⟩
  intro u hu k _ h
  let y := index A (s.portion A g) k
  have hx : mult A (s.portion A g) y ≤ s.U := by
    change decide (s.U < mult A (s.portion A g) y) = false at h; simp at h; omega
  have hl : g*s.w ≤ pair s.w g u := Nat.le_add_right _ _
  have hh : pair s.w g u ≤ (g+1)*s.w := by rw [Nat.succ_mul,pair]; omega
  have he := s.prefix_end A g y
  have := s.prefix_mono A hh y
  exact ⟨s.prefix_mono A hl y,by
    change s.prefixAt A (pair s.w g u) y ≤ s.prefixAt A (g*s.w) y+s.U; omega⟩

theorem row_eq {s : Spec} {k : Nat} (hk : k < s.m) (A : List Nat) (i : Nat) :
    let a := s.localId A i k
    s.rowsOf A i k =
      ⟨a,value A a,s.prefixAt A i a,decide (s.U < mult A (s.portion A (i/s.w)) a)⟩ := by
  simp only [rowsOf,extract,hk,ite_true,data,Function.comp_apply,Rule.pair_eta,arm,localId]; rfl

theorem sorted (s : Spec) (A : List Nat) (i : Nat) : s.Sorted (s.rowsOf A i) := by
  constructor
  · intro j hj k hk h
    rw [row_eq hj,row_eq hk]
    exact index_mono _ _ h
  · have hh : countHot s.m (s.rowsOf A i) = countHot s.m (s.data A (i/s.w)).heads := by
      apply total_congr
      intro k hk; simp only [rowsOf,extract,hk,ite_true]
    rw [hh]; exact s.heated_le A _

theorem row_bound {s : Spec} {k : Nat} (hk : k < s.m) (A : List Nat) (i : Nat) :
    (s.rowsOf A i k).id ≤ A.length+s.m ∧ (s.rowsOf A i k).rank ≤ A.length := by
  rw [row_eq hk]
  exact ⟨Nat.le_trans (index_bound A _ k) (Nat.add_le_add_left (Nat.le_of_lt hk) _),
    Nat.le_trans (mult_bound A (A.take (i*s.B)) _) (by rw [List.length_take]; omega)⟩

end Spec

end RangeMode.Cross
