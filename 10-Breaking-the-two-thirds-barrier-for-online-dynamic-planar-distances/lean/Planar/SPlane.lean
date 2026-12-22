module
public import Planar.SCarve

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QBox
variable {I : Type} {G : Ctx I} {T A : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat}
    {n m : I → Nat} {t : ∀ i, T i} {X Y : I → List Nat}
    {x y : ∀ i, Nat → A i} {p : I → Plane} {b : ∀ i, QBox.Bands (p i)}
    {Z : I → List QBox.Box} {v : I → Nat}

theorem cutBoxes (h : G.Points e x X) (q : G.Points e y Y)
    (tag : G.Idx (fun i => g i (t i))) (s : G.Idx n) (r : G.Idx m)
    (a : ∀ i, inside (X i) (n i)) (k : ∀ i, inside (Y i) (m i))
    (z : ∀ i, Cover (X i) (Y i) (p i) (Z i)) (u : G.Paid (fun i => seq box (Z i)) v)
    (c : G.Bound (fun i => (Z i).length+weight (Z i)) v) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i)) (Rect.carve (t i) (x i) (y i) (Z i))) v := by
  apply u.bind
  let H := G.extend (fun i => seq box (Z i))
  have f : Access G H id := (Access.refl G).ext
  have l : H.Points e x X := Keys.pull h f (fun _ => List.Subset.refl _)
  have d : H.Points e y Y := Keys.pull q f (fun _ => List.Subset.refl _)
  exact (carve (g:=g) (t:=t) l d (tag.ext _) (s.ext _) (r.ext _) a k z H.here.right).weaken c

theorem cutHalf (h : G.Points e x X) (tag : G.Idx (fun i => g i (t i))) (s : G.Idx n)
    (a : ∀ i, inside (X i) (n i)) (d : ∀ i, Diagonal (p i) (X i))
    (u : G.Fast (fun i => seq nat (X i))) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i))
      (Rect.carve (t i) (x i) (x i) (QBox.halves (depth (n i)) (X i))))
        (fun i => (X i).length) := by
  apply cutBoxes (g:=g) (t:=t) h h tag s s a a
    (fun i => halves_cover (a i).block (d i)) (halves u s a)
  apply Bound.product ((Small.const G 6).mul (s.2.log.add (Small.const _ 2)))
  intro i
  apply Nat.le_trans (Nat.add_le_add (halves_length _ _) (halves_weight _ _))
  unfold depth
  rw [Nat.mul_left_comm _ 2]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
  omega

theorem cutBands (h : G.Points e x X) (q : G.Points e y Y)
    (tag : G.Idx (fun i => g i (t i))) (s : G.Idx n) (r : G.Idx m)
    (a : ∀ i, inside (X i) (n i)) (k : ∀ i, inside (Y i) (m i)) (d : G.BandsAt b X Y)
    (u : G.Fast (fun i => seq nat (X i))) (w : G.Fast (fun i => seq nat (Y i))) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i))
      (Rect.carve (t i) (x i) (y i) (QBox.rectangles (b i) (depth (m i)) (X i) (Y i))))
        (fun i => (X i).length+(Y i).length) := by
  apply cutBoxes (g:=g) (t:=t) h q tag s r a k
    (fun i => (d.data i).cover (k i).block) (d.boxes s.2 r a k u w)
  apply Bound.product ((Small.const G 12).mul (r.2.log.add (Small.const _ 2)))
  intro i
  have l : (pass (b i) (X i) (Y i)).length ≤ (X i).length := List.length_filter_le _ _
  apply Nat.le_trans (Nat.add_le_add
    (Nat.le_trans (rectangles_length (d.data i) (k i).block)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) 3)) ((d.data i).dimension (k i).block))
  unfold depth
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

end Planar.SCPU.Ctx
