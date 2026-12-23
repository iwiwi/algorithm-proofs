module

public import Fast.VParent

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

abbrev stripe (q : Modulus) (xs : List ℕ) (b n d j : ℕ) :=
  line xs b n d (baseC q.toSlice) j

def Streams (q : Modulus) (v : Heap) (xs : List ℕ) (b n d p : ℕ) :=
  ∀ j, j < p → Holds q.R q.B (v 3) (place j (b*d)) (stripe q xs b n d j)

structure Step (a : Inv.Scale) (q : Modulus) (xs : List ℕ) (b n d k p : ℕ) : Prop
    extends Stage a q b d k p xs where
  fits : d*k*baseC q.toSlice ≤ q.R
  inside : b*(d*k) ∣ n

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {b n d p k i j c : ℕ} {xs : List ℕ}

theorem same_size (hc : 0 < c) (xs : List ℕ) (d i : ℕ) :
    (bucket (boost (d*c) c xs) (d*c) i).length = (bucket xs (d*c) i).length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [boost_snoc,bucket_append,bucket_append,List.length_append,List.length_append,ih]
    by_cases e : x/(d*c)=i <;> simp [bucket,inc_tag hc,e]

theorem stripe_length (g : Tab.Grid a b d p) (hp : xs.Perm (List.range a.N))
    (hj : j < p) (q : Modulus) (n : ℕ) : (stripe q xs b n d j).length=b*d := by
  rw [stripe,line_length,g.length hp hj]

namespace Step
variable (s : Step a q xs b n d k p)
include s

theorem child (hj : j < p) (hi : i < k) :
    (bucket (boosted q (d*baseC q.toSlice) (stripe q xs b n (d*k) j))
      (d*baseC q.toSlice) i).length = b*d := by
  rw [boosted,stripe,line_refine (base_pos _) s.inside hi]
  exact stripe_length s.grid.next s.perm (major_index hj hi) _ _

theorem old (hj : j < p) :
    Parent a q (place j (b*(d*k))) (b*d) k (d*baseC q.toSlice) (stripe q xs b n (d*k) j) := by
  have h := s.toStage.parent hj
  refine ⟨h.zone,s.small,Nat.mul_pos h.radix (base_pos _),?_,h.full,?_,?_,?_⟩
  · rw [Nat.mul_right_comm]; exact s.fits
  · rw [stripe_length s.grid s.perm hj]; ring
  · rw [Nat.mul_right_comm]
    exact line_digits s.grid.dp (base_pos _) _ _ _ _
  intro i hi
  rw [← same_size (base_pos _)]
  exact s.child hj hi

theorem updated (hj : j < p) :
    Parent a q (place j (b*(d*k))) (b*d) k (d*baseC q.toSlice)
      (boosted q (d*baseC q.toSlice) (stripe q xs b n (d*k) j)) := by
  have h := s.old hj
  exact ⟨h.zone,h.small,h.radix,h.width,h.full,(boost_length _ _ _).trans h.len,
    boost_digits (base_pos _) s.grid.next.dp h.digits,fun _ hi => s.child hj hi⟩

end Step

structure Progress (q : Modulus) (m v : Heap) (xs : List ℕ) (b n d k p j : ℕ) : Prop where
  ready : Ready q v
  input : v 0=m 0
  done : Streams q v xs b n d (j*k)
  left : ∀ t, j ≤ t → t < p →
    Holds q.R q.B (v 3) (place t (b*(d*k))) (stripe q xs b n (d*k) t)

theorem Progress.after (s : Step a q xs b n d k p) (e : Progress q m v xs b n d k p j)
    (hj : j < p) (tu : Ready q u) (eu : u 0=v 0)
    (region : Region v u (place j (b*(d*k))) (loc (place j (b*(d*k))) (b*d) k))
    (hc : Children q u (place j (b*(d*k))) (b*d) k (d*baseC q.toSlice)
      (boosted q (d*baseC q.toSlice) (stripe q xs b n (d*k) j))) :
    Progress q m u xs b n d k p (j+1) := by
  refine ⟨tu,eu.trans e.input,?_,?_⟩
  · intro t ht
    by_cases h : t < j*k
    · apply (e.done t h).congr q.Bp
      intro x hx
      have he := major_index (i:=0) hj s.kp
      rw [Nat.add_zero] at he
      rw [stripe_length s.grid.next s.perm (h.trans he)] at hx
      have hl := place_later h (b*d)
      have hw : place (j*k) (b*d)=place j (b*(d*k)) := by unfold place; ring
      rw [hw] at hl
      apply region _ (Or.inl _)
      have := s.grid.next.sp
      omega
    have hi : t-j*k < k := by rw [Nat.succ_mul] at ht; omega
    have h' := (hc _ hi).2
    rw [boosted,stripe,line_refine (base_pos _) s.inside hi,major_place,
      Nat.add_sub_of_le (by omega)] at h'
    exact h'
  intro t hl ht
  apply (e.left t (by omega) ht).congr q.Bp
  intro x _
  apply region _ (Or.inr _)
  rw [major_end]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)).trans (Nat.le_add_right _ _)

end Fast.Vec
