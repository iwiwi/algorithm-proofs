module
public import Planar.SDeck

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {b : I → Pane} {X : ∀ i, List (b i).p.V}

structure Opened (G : Ctx I) (b : I → Pane) (X : ∀ i, List (b i).p.V) : Prop where
  window : G.Window b
  extras : G.Fast (fun i => seq (fun x => nat ((b i).a.v x)) (X i))
  few : G.Small (fun i => (X i).length)
  get : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x y : ∀ l, (b (f l)).p.V⦄,
    Access G H f → (∀ l, (b (f l)).p.active (x l) ∨ x l ∈ X (f l)) →
      (∀ l, (b (f l)).p.active (y l) ∨ y l ∈ X (f l)) →
      H.Idx (fun l => (b (f l)).a.v (x l)) → H.Idx (fun l => (b (f l)).a.v (y l)) →
      H.Idx (fun l => (b (f l)).cost (x l) (y l))

theorem Window.closed (z : G.Window b) : G.Opened b (fun _ => []) :=
  ⟨z,G.null,Small.const _ 0,fun ⦃_ _ _ _ _⦄ h a b =>
    z.price h (fun i => (a i).resolve_right (List.not_mem_nil)) (fun i =>
      (b i).resolve_right (List.not_mem_nil))⟩

theorem Opened.pull (z : G.Opened b X) (q : Access G H f) :
    H.Opened (fun l => b (f l)) (fun l => X (f l)) :=
  ⟨z.window.pull q,z.extras.pull q,z.few.pull q,fun ⦃_ _ _ _ _⦄ h => z.get (q.comp h)⟩

variable {d : I → Deck} {S A : ∀ i, (d i).V → Prop} {c : ∀ i, Crop (d i) (S i) (A i)}
    {j : ∀ i, (d i).C.I} {x y : ∀ i, (d i).V}

structure Aisle (G : Ctx I) {d : I → Deck} {S A : ∀ i, (d i).V → Prop}
    (c : ∀ i, Crop (d i) (S i) (A i)) : Prop where
  tags : G.Codes (A:=fun i => (d i).C.I) (fun i => (d i).tag)
  codes : G.Codes (A:=fun i => (d i).V) (fun i => (d i).b.a.v)
  ids : G.Fast (fun i => seq (fun t => nat ((d i).tag t)) (c i).ids)
  piece : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : ∀ l, (d (f l)).C.I⦄,
    Access G H f → (∀ l, j l ∈ (c (f l)).ids) → H.Idx (fun l => (d (f l)).tag (j l)) →
    H.Opened (fun l => (d (f l)).child (j l)) (fun l => (c (f l)).extra (j l)) ∧
    H.Fast (fun l => seq (fun x => nat (((d (f l)).a (j l)).v x)) ((c (f l)).rows (j l)))

theorem Aisle.pull (z : G.Aisle c) (q : Access G H f) :
    H.Aisle (d:=fun l => d (f l)) (S:=fun l => S (f l)) (A:=fun l => A (f l))
      (fun l => c (f l)) :=
  ⟨z.tags.pull q,z.codes.pull q,z.ids.pull q,fun ⦃_ _ _ _⦄ h => z.piece (q.comp h)⟩

theorem Plot.names {T V : I → Type} {g : ∀ i, T i → Nat} {e f : ∀ i, V i → Nat}
    {R : ∀ i, List (Rect (T i) (V i))} {s : I → Nat}
    (p : G.Plot g e R s) (h : ∀ i x, e i x = f i x) : G.Plot g f R s := by
  have z : e = f := funext fun i => funext (h i)
  exact z ▸ p

theorem Aisle.plotPiece (z : G.Aisle c) (m : ∀ i, j i ∈ (c i).ids)
    (k : G.Idx (fun i => (d i).tag (j i))) :
    G.Plot (T:=fun i => (d i).C.I) (V:=fun i => (d i).V) (fun i => (d i).tag)
      (fun i => (d i).b.a.v) (fun i => (c i).piece (j i))
      (fun i => ((c i).rows (j i)).length) := by
  obtain ⟨w,r⟩ := z.piece (j:=j) (Access.refl G) m k
  let B := fun i => (d i).child (j i)
  let U := fun i => (c i).rows (j i)
  let X := fun i => (c i).extra (j i)
  let tag := fun i => (d i).tag (j i)
  have v : G.PanePlot B tag (fun i => (B i).full (U i) (X i)) U :=
    @Window.full I G B U X tag w.window k r (fun i => (c i).marks (j i)) w.extras w.few
  have y := @Plot.names I G (fun _ => Unit) (fun i => (B i).p.V) (fun i _ => tag i)
    (fun i => (B i).a.v) (fun i x => (d i).b.a.v ((d i).link (j i) x))
    (fun i => (B i).full (U i) (X i)) (fun i => (U i).length)
    v (fun i x => (d i).names (j i) x)
  exact Plot.push (V:=fun i => (B i).p.V) (T:=fun _ => Unit)
    (R:=fun i => (B i).full (U i) (X i)) (fun i => (d i).link (j i)) (fun i _ => j i)
    (fun i => (d i).tag) (fun i => (d i).b.a.v) y

theorem Aisle.plot (z : G.Aisle c) :
    G.Plot (T:=fun i => (d i).C.I) (V:=fun i => (d i).V) (fun i => (d i).tag)
      (fun i => (d i).b.a.v) (fun i => (c i).rects) (fun i => (c i).work) := by
  let U := fun i => (d i).C.I
  let l := fun i => (c i).ids
  let t := fun i x => nat ((d i).tag x)
  have f := G.item_access (A:=U) l t
  apply Plot.join (A:=U) (L:=l) (code:=t) z.ids _ _ (fun i => (c i).piece)
    (fun i x => ((c i).rows x).length)
  exact (z.pull f).plotPiece (j:=fun i => i.x) (fun i => i.mem)
    ⟨G.item_code l t,(z.tags.pull f).count (fun i => i.x)⟩


theorem Aisle.price (z : G.Aisle c) (m : ∀ i, (d i).shows (S i) (A i) (j i) (x i) (y i))
    (v : G.Idx (fun i => (d i).tag (j i))) (s : G.Idx (fun i => (d i).b.a.v (x i)))
    (t : G.Idx (fun i => (d i).b.a.v (y i))) :
    G.Idx (fun i => (d i).price (j i) (x i) (y i)) := by
  let X := fun i => (m i).choose
  let Y := fun i => (m i).choose_spec.choose
  have a := fun i => (m i).choose_spec.choose_spec
  have p := fun i => ((c i).has (j i) (X i)).mpr (a i).2.2.1
  have q := fun i => ((c i).has (j i) (Y i)).mpr (a i).2.2.2
  have h := z.piece (j:=j) (Access.refl G)
    (fun i => (c i).listed _ _ (a i).2.2.1) v
  have sx := s.same (y:=fun i => ((d i).a (j i)).v (X i)) (by
    intro i;rw [(d i).names];exact congrArg _ (a i).1.symm)
  have ty := t.same (y:=fun i => ((d i).a (j i)).v (Y i)) (by
    intro i;rw [(d i).names];exact congrArg _ (a i).2.1.symm)
  have r := h.1.get (x:=X) (y:=Y) (Access.refl G)
    (fun i => (List.mem_append.mp (p i)).imp_left ((c i).marks _ _))
    (fun i => (List.mem_append.mp (q i)).imp_left ((c i).marks _ _)) sx ty
  apply r.same
  intro i
  exact ((d i).local_price (j i) (X i) (Y i)).symm.trans
    (congr (congrArg ((d i).price (j i)) (a i).1) (a i).2.1)

theorem Aisle.entries (z : G.Aisle c) :
    G.Entries (T:=fun i => (d i).C.I) (A:=fun i => (d i).V)
      (fun i => (d i).tag) (fun i => (d i).b.a.v) (fun i => (c i).rects)
      (fun i => (d i).price) := by
  intro J H f t x y a m u v r s l
  exact (z.pull a).price (j:=fun i => (t i).id) (x:=x) (y:=y)
    (fun i => (c _).tiled.member (m i) (u i) (v i)) r s l

end Planar.SCPU.Ctx
