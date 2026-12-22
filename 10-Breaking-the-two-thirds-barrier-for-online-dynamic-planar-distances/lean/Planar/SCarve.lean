module
public import Planar.STiling

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QBox
variable {I : Type} {G : Ctx I} {T A : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {n m : I → Nat}
    {t : ∀ i, T i} {U X Y : I → List Nat}
    {x y : ∀ i, Nat → A i} {p : I → Plane} {Z : I → List QBox.Box}

def Points (G : Ctx I) {A : I → Type} (e : ∀ i, A i → Nat) (x : ∀ i, Nat → A i)
    (X : I → List Nat) :=
  G.Keys (A:=fun _ => Nat) X (fun _ => nat) (fun i j => e i (x i j))

theorem axis (h : G.Points e x X) (s : G.Idx n) (a : ∀ i, inside (X i) (n i))
    (v : G.Fast (fun i => seq nat (X i))) :
    G.Paid (fun i => seq (fun z => nat (e i z)) (Rect.axis (x i) (X i)))
      (fun i => (X i).length) := by
  apply (ordered v s a).bind
  let L := fun i => QFast.order (X i)
  let H := G.extend (fun i => seq nat (L i))
  let J := H.atNat L
  have f : Access G J Item.i := ⟨fun _ => rfl,J.here.left.left⟩
  have z := h (x:=fun i : NatItem L => i.x) f (fun i => List.mem_mergeSort.mp i.mem) J.here.right
  have k := mapLinear (G:=H) (A:=fun _ => Nat) (code:=fun _ => nat) (L:=L)
    H.here.right (fun i j => nat (e i (x i j))) z.1
  refine Paid.same (k.le ?_) ?_
  · intro i;simp [L,QFast.order]
  · intro i;rw [Rect.axis,seq_map]

theorem raw_clean (v : G.Fast (fun i => seq (Rect.raw (g i) (e i)) (R i))) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i)) (Rect.clean (R i))) (fun i => (R i).length) := by
  let C := fun i => Rect.raw (g i) (e i)
  let L := fun i => Rect (T i) (A i)
  apply keepList (A:=L) (L:=R) (code:=C) v
    (fun _ z => decide (0 < z.row.length ∧ 0 < z.col.length))
  have y := G.item_code R C
  apply Test.same (y.right.left.empty.neg.and y.right.right.empty.neg)
  intro i
  simp only [C,Rect.raw,tl,hd]
  cases i.x.row <;> cases i.x.col <;> simp

theorem box_map (h : G.Points e x X) (q : G.Points e y Y)
    (tag : G.Idx (fun i => g i (t i))) (s : G.Idx n) (r : G.Idx m)
    (a : ∀ i, inside (X i) (n i)) (b : ∀ i, inside (Y i) (m i))
    (z : ∀ i, Cover (X i) (Y i) (p i) (Z i)) (v : G.Fast (fun i => seq box (Z i))) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i)) ((Z i).map (Rect.fromBox (t i) (x i) (y i))))
      (fun i => (Z i).length + weight (Z i)) := by
  let H := G.atItem (A:=fun _ => QBox.Box) Z (fun _ => box)
  have j : Access G H Item.i := item_access ..
  have u := G.item_code (A:=fun _ => QBox.Box) Z (fun _ => box)
  have l : ∀ v : Item (A:=fun _ => QBox.Box) Z, v.x.rows ⊆ X v.i :=
    fun v => ((z _).inside _ v.mem).1
  have d : ∀ v : Item (A:=fun _ => QBox.Box) Z, v.x.cols ⊆ Y v.i :=
    fun v => ((z _).inside _ v.mem).2
  have row := axis (A:=fun v => A v.i) (e:=fun v => e v.i) (x:=fun v => x v.i)
    (G:=H) (X:=fun v => v.x.rows) (Keys.pull h j l) (s.pull j)
    (fun i _ w => a _ _ (l i w)) u.left
  have col := axis (A:=fun v => A v.i) (e:=fun v => e v.i) (x:=fun v => y v.i)
    (G:=H) (X:=fun v => v.x.cols) (Keys.pull q j d) (r.pull j)
    (fun i _ w => b _ _ (d i w)) u.right
  refine Paid.same (mapAll (A:=fun _ => QBox.Box) (code:=fun _ => box) (L:=Z) v
    (fun i z => Rect.raw (g i) (e i) (Rect.fromBox (t i) (x i) (y i) z))
    (fun _ => QBox.Box.dim) ?_) (by intro i;rw [seq_map])
  exact ((tag.pull j).1.paid _).pair ((row.le (fun _ => Nat.le_add_right ..)).pair
    (col.le (fun _ => Nat.le_add_left ..)))

theorem carve (h : G.Points e x X) (q : G.Points e y Y)
    (tag : G.Idx (fun i => g i (t i))) (s : G.Idx n) (r : G.Idx m)
    (a : ∀ i, inside (X i) (n i)) (b : ∀ i, inside (Y i) (m i))
    (z : ∀ i, Cover (X i) (Y i) (p i) (Z i)) (v : G.Fast (fun i => seq box (Z i))) :
    G.Paid (fun i => seq (Rect.raw (g i) (e i)) (Rect.carve (t i) (x i) (y i) (Z i)))
      (fun i => (Z i).length + weight (Z i)) := by
  apply (box_map (g:=g) (t:=t) h q tag s r a b z v).bind
  exact (raw_clean (g:=g) (e:=e) (R:=fun i =>
      (Z i).map (Rect.fromBox (t i) (x i) (y i))) (localVal ..)).le
    (by intro i;simp)

end Planar.SCPU.Ctx
