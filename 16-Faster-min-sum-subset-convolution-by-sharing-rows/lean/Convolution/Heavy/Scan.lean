module

public import Convolution.Heavy.Pieces

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A linear-bit scan per piece, and a bound on the size of each
minimum returned to the serial parent. -/

namespace MSSC.Heavy
open Wide

namespace Row

variable {A I : Type} [Model A] {n m j : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item}

def minimum (h : Row n x q s l) :
    Work n x (fun i => leastAt (q i) (l i)) (fun i => (l i).length*(q i).w) := by
  let b i := (l i).length*(q i).w
  let v i := (l i).map (q i).val
  have w : Within n (fun i => (l i).length) b :=
    .by_le fun _ => Nat.le_mul_of_pos_right _ (h.data.pos _)
  have c : Within n (fun i => (v i).length) b := by simp only [v,List.length_map]; exact w
  have hc : Within n (fun i => mass (l i) (fun _ => (q i).w+1)) b := by
    simp only [mass_const,Nat.mul_add,Nat.mul_one]
    exact (Within.refl n b).add w
  have g := (h.data.member l).value (h.short.arg x)
  have f : Work n x v b := (h.get.work _).collect (w:=fun i _ => (q i).w) g.code hc
  have hv (i a) (ha : a ∈ v i) : a.natAbs ≤ 2^((q i).w+2) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact (q i).bound (h.eligible _ _ ht)
  refine Wide.scan (k:=width q) f ?_ ?_ hv ((Within.refl _ _).add ((Poly.const 2).within _)) c ?_
  · simp only [List.length_map]; exact h.small
  · intro i; simp only [List.length_map]; exact h.pos _
  · simp only [List.length_map]; exact .refl _ _

def scanPiece (h : Row n x q s l) (hp : Fast n x (fun i => pieces (m i) (l i)))
    (hm : Known n x m) (pos : ∀ i, 0 < m i) (hj : Known n x j) :
    Work n x (fun i => partialMin (q i) (m i) (l i) (j i)) (fun i => m i*(q i).w) := by
  let r i := part (m i) (l i) (j i)
  have a : Row n x q s r :=
    ⟨h.data,h.valid,h.key,(h.get.head (emptyItem _)).cons (hp.get hj),
      fun _ => Nat.succ_pos _,fun _ _ e => h.eligible _ _ (part_mem (h.pos _) e),
      (hm.small.add (.const 1)).le fun _ => piece_length (pos _) ..⟩
  apply a.minimum.budget
  apply ((Within.refl _ _).factor (.const 2)).mono
  intro i
  rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (piece_length (pos i) ..) (by have := pos i; omega))

theorem absPiece (h : Row n x q s l) (i m j) :
    (partialMin (q i) m (l i) j).natAbs ≤ 2^((q i).w+2) := by
  obtain ⟨a,ha,e⟩ := List.mem_map.mp (piece_min (q i) m j (l i)).1
  rw [← e]
  exact (q i).bound (h.eligible _ _ (part_mem (h.pos _) ha))

end Row
end MSSC.Heavy
