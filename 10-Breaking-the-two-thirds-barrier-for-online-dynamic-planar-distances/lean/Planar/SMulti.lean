module
public import Planar.SWitness

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QFast QSettle QCircuit
variable {I : Type} {G : Ctx I} {T A E : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → A i → A i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {P : ∀ i, QSettle.Problem (A i) (E i)}
    {L X : ∀ i, List (A i)} {s : ∀ i, A i} {r : ∀ i, Labels (A i)}
    {k N W B D : I → Nat} {δ : ∀ i, A i → Nat}

theorem Shelves.multiple (u : G.Shelves g e R d s L r)
    (idx : ∀ i, Index (A i) (N i)) (inj : ∀ i x y, e i x = e i y → x = y)
    (h : G.Idx k) (y : G.Count W)
    (t : ∀ i, SearchProof (P i) (δ i))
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
  have y' := v.solve y h inj (fun i => (t i).plan (idx i) (m i) (v.valid i).choose_spec
    (c i) (inj i) (list i) (mem i) (small i))
  apply y'.double
  intro i
  simp only [price,build,Rect.count_eq,Rect.volume_eq]
  have := (cover i).count;omega

theorem multiple (tags : G.Codes g) (names : G.Codes e)
    (src : G.Idx (fun i => e i (s i))) (read : G.Entries g e R d)
    (tiles : G.Paid (fun i => seq (Rect.raw (g i) (e i)) (R i)) D)
    (labels : G.Paid (fun i => seq (Rect.seedCode (e i) (r i)) (L i)) D)
    (num : G.Count D) (dim : ∀ i, (L i).length+Rect.volume (R i)+k i ≤ D i)
    (label : ∀ i v, v ∈ L i → (r i v).getD 0 ≤ B i) (lim : G.Count B)
    (idx : ∀ i, Index (A i) (N i)) (inj : ∀ i x y, e i x = e i y → x = y)
    (h : G.Idx k) (y : G.Count W)
    (t : ∀ i, SearchProof (P i) (δ i))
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
  exact (w.multiple idx inj (h.pull a) y t cover seed list mem cap small).le dim

end Planar.SCPU.Ctx

namespace Planar.SCPU.Ctx
open QFast QSettle QCircuit Cell

variable {I : Type} {G : Ctx I} {T V E : I → Type}
  {e : ∀ i, V i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → V i → V i → Nat}
  {P : ∀ i, QSettle.Problem (V i) (E i)} {R : ∀ i, List (Rect (T i) (V i))}
  {s : ∀ i, V i} {δ : ∀ i, V i → Nat} {W B k n t : I → Nat}
  {X L : ∀ i, List (V i)} {r : ∀ i, Labels (V i)}

theorem Job.multiple (p : G.Job g e R d P t) (work : G.Count t)
    (src : G.Idx (fun i => e i (s i))) (start : ∀ i, SearchProof (P i) (δ i))
    (idx : ∀ i, Index (V i) (n i)) (seeds : ∀ i, Seeds (P i) (L i) (r i))
    (raw : G.Paid (fun i => seq (Rect.seedCode (e i) (r i)) (L i)) t)
    (len : G.Bound (fun i => (L i).length) t)
    (small : ∀ i v, v ∈ L i → (r i v).getD 0 ≤ B i) (cost : G.Count B)
    (limit : ∀ i v, (P i).active v → δ i v ≤ W i) (fee : G.Count W)
    (list : ∀ i, (X i).Nodup) (mem : ∀ i x, x ∈ X i ↔ (P i).active x)
    (cap : ∀ i, (X i).length ≤ k i) (h : G.Idx k) (u : G.Bound k t) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (X i)) t := by
  let D := fun i => (L i).length+Rect.volume (R i)+k i+t i
  have low : G.Bound t D := Bound.le G (fun i => Nat.le_add_left ..)
  have hi : G.Bound D t := ((len.add p.plot.dim).add u).add (Bound.self G t)
  have q := Ctx.multiple p.tags p.codes src p.prices (p.plot.write.weaken low) (raw.weaken low)
    (hi.count work) (fun i => Nat.le_add_right ..) small cost idx p.inj h fee start
    p.covers seeds list mem cap limit
  exact q.weaken hi

end Planar.SCPU.Ctx
