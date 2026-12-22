module
public import Planar.SShelves

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QFast QSettle QCircuit
variable {I : Type} {G : Ctx I} {T A E : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → A i → A i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {P : ∀ i, Problem (A i) (E i)}
    {L X : ∀ i, List (A i)} {s : ∀ i, A i} {r : ∀ i, Labels (A i)}
    {k N W B D : I → Nat} {δ : ∀ i, A i → Nat}

theorem Bound.double {n m : I → Nat} (G : Ctx I) (h : ∀ i, n i ≤ 2*(m i+1)) :
    G.Bound n m :=
  ⟨1,fun i => Nat.le_trans (h i) (Nat.mul_le_mul_right _ (by simpa [scale] using G.log_pos i))⟩

theorem Paid.double {n m : I → Nat} {v : I → Cell} (p : G.Paid v n)
    (h : ∀ i, n i ≤ 2*(m i+1)) : G.Paid v m := p.weaken (Bound.double G h)

theorem Shelves.solve (u : G.Shelves g e R d s L r)
    (idx : ∀ i, Index (A i) (N i)) (inj : ∀ i x y, e i x = e i y → x = y)
    (h : G.Idx k) (y : G.Count W)
    (t : ∀ i, Starts (P i) (s i) (δ i))
    (cover : ∀ i, Rect.Cover (d i) (R i) (Arc (P i))) (seed : ∀ i, Seeds (P i) (L i) (r i))
    (list : ∀ i, (X i).Nodup) (mem : ∀ i x, x ∈ X i ↔ (P i).active x)
    (cap : ∀ i, (X i).length ≤ k i) (small : ∀ i v, (P i).active v → δ i v ≤ W i) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (X i))
      (fun i => (L i).length+Rect.volume (R i)+k i) := by
  have v := u.catalog cover
  have c : ∀ i, (idx i).count (fun x => (P i).active (id x)) ≤ k i := by
    intro i
    change (idx i).count (P i).active ≤ k i
    rw [(idx i).count_list (list i) (mem i)]
    exact cap i
  have m : ∀ i, Matches (P i) (Rect.book (s i) (d i) (R i) (L i) (r i)) :=
    fun i => linked _ ((cover i).rep _) (seed i)
  apply (v.plan y h inj idx (fun _ => id) t m (fun _ x _ => ⟨x,rfl⟩)
    c list mem small).double
  intro i
  simp only [price,build,Rect.count_eq,Rect.volume_eq]
  have := (cover i).count;omega

theorem solve (tags : G.Codes g) (names : G.Codes e)
    (src : G.Idx (fun i => e i (s i))) (read : G.Entries g e R d)
    (tiles : G.Paid (fun i => seq (Rect.raw (g i) (e i)) (R i)) D)
    (labels : G.Paid (fun i => seq (Rect.seedCode (e i) (r i)) (L i)) D)
    (num : G.Count D) (dim : ∀ i, (L i).length+Rect.volume (R i)+k i ≤ D i)
    (label : ∀ i v, v ∈ L i → (r i v).getD 0 ≤ B i) (lim : G.Count B)
    (idx : ∀ i, Index (A i) (N i)) (inj : ∀ i x y, e i x = e i y → x = y)
    (h : G.Idx k) (y : G.Count W)
    (t : ∀ i, Starts (P i) (s i) (δ i))
    (cover : ∀ i, Rect.Cover (d i) (R i) (Arc (P i))) (seed : ∀ i, Seeds (P i) (L i) (r i))
    (list : ∀ i, (X i).Nodup) (mem : ∀ i x, x ∈ X i ↔ (P i).active x)
    (cap : ∀ i, (X i).length ≤ k i) (small : ∀ i v, (P i).active v → δ i v ≤ W i) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (X i)) D := by
  have vol := num.mono (b:=fun i => Rect.volume (R i)) (by intro i;have := dim i;omega)
  have size := num.mono (b:=fun i => (L i).length) (by intro i;have := dim i;omega)
  have t₁ := vol.mono (b:=fun i => (R i).length) (fun i => (cover i).count)
  have prep : G.Paid (fun i => Vector.pack (Rect.store (g i) (e i)) (R i)) D := by
    apply tiles.bind
    have p := rectangles (g:=g) (e:=e) (R:=R) (G.localVal _) vol
    apply (p.double (m:=D) (by intro i;have := dim i;have := (cover i).count;omega)).bind
    exact (pack (A:=fun i => Rect (T i) (A i)) (code:=fun i => Rect.store (g i) (e i))
      (L:=R) (localVal (G.extend (fun i => seq (Rect.raw (g i) (e i)) (R i))) _) t₁).le (t:=D) (by intro i;have := dim i;have := (cover i).count;omega)
  have z : G.Paid (fun i => Vector.pack (Rect.seedCode (e i) (r i)) (L i)) D := by
    apply labels.bind
    exact (pack (A:=A) (code:=fun i => Rect.seedCode (e i) (r i)) (L:=L)
      (localVal ..) size).le (by intro i;have := dim i;omega)
  apply (prep.pair z).bind
  let K := G.extend (fun i => pair (Vector.pack (Rect.store (g i) (e i)) (R i))
    (Vector.pack (Rect.seedCode (e i) (r i)) (L i)))
  have a : Access G K id := (Access.refl G).ext
  have w : K.Shelves g e R d s L r :=
    ⟨tags.pull a,names.pull a,src.pull a,vol,⟨K.here.right.left,t₁⟩,⟨K.here.right.right,size⟩,
      ⟨_,lim,label⟩,read.pull a⟩
  exact (w.solve idx inj (h.pull a) y t cover seed list mem cap small).le dim

end Planar.SCPU.Ctx
