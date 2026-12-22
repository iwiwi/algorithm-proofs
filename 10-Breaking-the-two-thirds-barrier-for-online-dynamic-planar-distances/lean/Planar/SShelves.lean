module
public import Planar.SRooms

@[expose] public section

namespace Planar.SCPU
open Cell QFast QSettle

namespace Rect
variable {T V : Type} {e : V → Nat} {s : V} {d : T → V → V → Nat}
    {R : List (Rect T V)} {L : List V} {r : Labels V} {i : Nat}

def book (s : V) (d : T → V → V → Nat) (R : List (Rect T V)) (L : List V) (r : Labels V) :=
  assemble s (R.map (tile s d)) L r
def seedCode (e : V → Nat) (r : Labels V) (v : V) := pair (nat (e v)) (token (r v))

theorem volume_eq (s : V) (d : T → V → V → Nat) (R : List (Rect T V))
    (L : List V) (r : Labels V) : (book s d R L r).volume = L.length+volume R := by
  rw [book,assembled,grid_eq]
theorem count_eq (s : V) (d : T → V → V → Nat) (R : List (Rect T V))
    (L : List V) (r : Labels V) : (book s d R L r).count = L.length+R.length := by
  simp [book,assemble,library,pages]
theorem quiet (a : (book s d R L r).count ≤ i) (x : Frame) :
    ((book s d R L r).get i).front x = none := by
  unfold book assemble library at *
  dsimp only at *
  simp [List.getElem?_eq_none a,Page.front]
theorem seed_at (h : i < L.length) :
    (book s d R L r).get i = Page.seed L[i] (r L[i]) := by
  unfold book assemble library pages
  dsimp only
  rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem h]
  rfl
theorem rect_at (a : L.length ≤ i) (h : i-L.length < R.length) :
    (book s d R L r).get i = Page.rect (tile s d R[i-L.length]) := by
  unfold book assemble library pages
  dsimp only
  rw [List.getElem?_append_right (by simpa),List.length_map,List.getElem?_map,
      List.getElem?_map,List.getElem?_eq_getElem h]
  rfl
end Rect

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {T A : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → A i → A i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {p q : ∀ i, Page (A i)}
    {L : ∀ i, List (A i)} {s : ∀ i, A i} {j : I → Nat} {c : I → Option Nat}
    {r : ∀ i, Labels (A i)} {P : I → Bool}

theorem Sheet.same (a : G.Sheet e p) (h : ∀ i, p i = q i) : G.Sheet e q :=
  funext h ▸ a

theorem Sheet.sides (v : G.Test P)
    (l : (G.on (fun i => P i = true)).Sheet (A:=fun i => A i) (fun i => e i) (fun i => p i))
    (b : (G.on (fun i => P i = false)).Sheet (A:=fun i => A i) (fun i => e i) (fun i => p i)) :
    G.Sheet e p := by
  refine ⟨Ctx.sides v l.seed b.seed,Opt.sides v l.offer b.offer,
    Idx.sides v l.rows b.rows,Idx.sides v l.cols b.cols,?_,?_⟩
  · intro J H f j k u y z
    apply Num.sides (v.pull u)
    · exact l.score (f:=fun w : {w // P (f w) = true} => ⟨f w.val,w.property⟩)
        ⟨fun w => u.size w.val,u.env.use Subtype.val⟩ (y.use Subtype.val) (z.use Subtype.val)
    · exact b.score (f:=fun w : {w // P (f w) = false} => ⟨f w.val,w.property⟩)
        ⟨fun w => u.size w.val,u.env.use Subtype.val⟩ (y.use Subtype.val) (z.use Subtype.val)
  · intro J H f j u y
    apply Idx.sides (v.pull u)
    · exact l.vertex (f:=fun w : {w // P (f w) = true} => ⟨f w.val,w.property⟩)
        ⟨fun w => u.size w.val,u.env.use Subtype.val⟩ (y.use Subtype.val)
    · exact b.vertex (f:=fun w : {w // P (f w) = false} => ⟨f w.val,w.property⟩)
        ⟨fun w => u.size w.val,u.env.use Subtype.val⟩ (y.use Subtype.val)

theorem Sheet.source (u : G.Idx (fun i => e i (s i))) (z : G.Opt c) :
    G.Sheet e (fun i => .seed (s i) (c i)) :=
  ⟨Test.const G true,z,Idx.const G 0,Idx.const G 0,
    fun ⦃_ _ _ _ _⦄ _ _ _ => Num.const _ 0, fun ⦃_ _ _ _⦄ q _ => u.pull q⟩

structure Shelves (G : Ctx I) {T A : I → Type} (g : ∀ i, T i → Nat) (e : ∀ i, A i → Nat)
    (R : ∀ i, List (Rect (T i) (A i))) (d : ∀ i, T i → A i → A i → Nat)
    (s : ∀ i, A i) (L : ∀ i, List (A i)) (r : ∀ i, Labels (A i)) : Prop where
  tags : G.Codes g
  names : G.Codes e
  src : G.Idx (fun i => e i (s i))
  volume : G.Count (fun i => Rect.volume (R i))
  tiles : G.Vec (A:=fun i => Rect (T i) (A i)) (fun i => Rect.store (g i) (e i)) R
  seeds : G.Vec (A:=A) (fun i => Rect.seedCode (e i) (r i)) L
  label : ∃ w, G.Count w ∧ ∀ i x, x ∈ L i → (r i x).getD 0 ≤ w i
  read : G.Entries g e R d

theorem Shelves.pull (a : G.Shelves g e R d s L r) (u : Access G H f) :
    H.Shelves (T:=fun j => T (f j)) (A:=fun j => A (f j)) (fun j => g (f j))
      (fun j => e (f j)) (fun j => R (f j)) (fun j => d (f j)) (fun j => s (f j))
      (fun j => L (f j)) (fun j => r (f j)) := by
  obtain ⟨w,c,b⟩ := a.label
  exact ⟨a.tags.pull u,a.names.pull u,a.src.pull u,a.volume.pull u,a.tiles.pull u,
    a.seeds.pull u,⟨_,c.pull u,fun _ => b _⟩,a.read.pull u⟩

theorem Shelves.page (a : G.Shelves g e R d s L r) (k : G.Idx j)
    (h : ∀ i, j i < (Rect.book (s i) (d i) (R i) (L i) (r i)).count) :
    G.Sheet e (fun i => (Rect.book (s i) (d i) (R i) (L i) (r i)).get (j i)) := by
  let p := fun i => decide (j i < (L i).length)
  have y : G.Test p := k.lt a.seeds.size
  apply Sheet.sides y
  · let U := {i // p i = true}
    have b (i : U) := (of_decide_eq_true i.property : j i < (L i).length)
    have z := a.pull (Access.use G (Subtype.val : U → _))
    have v := z.seeds.read (k.use Subtype.val) b
    obtain ⟨_,c,m⟩ := z.label
    apply Sheet.same (Sheet.source (e:=fun i : U => e i)
      (A:=fun i : U => A i) (s:=fun i : U => (L i)[j i]'(b i))
      (c:=fun i : U => r i ((L i)[j i]'(b i)))
      ⟨v.left,z.names.count _⟩ ⟨v.right,c.mono (fun i => m i _ (List.getElem_mem (b i)))⟩)
    exact fun i => (Rect.seed_at (b i)).symm
  · let U := {i // p i = false}
    have b (i : U) : (L i).length ≤ j i := Nat.le_of_not_gt (of_decide_eq_false i.property)
    have c (i : U) : j i-(L i).length < (R i).length := by
      have q := h i;rw [Rect.count_eq] at q;have := b i;omega
    let t := fun i : U => (R i)[j i-(L i).length]'(c i)
    have z := a.pull (Access.use G (Subtype.val : U → _))
    have v := z.tiles.read ((k.use Subtype.val).sub z.seeds.size) c
    have mem (i : U) : t i ∈ R i := List.getElem_mem _
    have m := SheetBox.make (z:=t) v z.tags (z.volume.mono
      (fun i => QCircuit.dominates Rect.dim (mem i)))
    apply Sheet.same (m.page z.names z.read mem z.src)
    exact fun i => (Rect.rect_at (b i) (c i)).symm

end Ctx

namespace Ctx
variable {I : Type} {G : Ctx I} {T A : I → Type}
    {e : ∀ i, A i → Nat} {g : ∀ i, T i → Nat} {d : ∀ i, T i → A i → A i → Nat}
    {R : ∀ i, List (Rect (T i) (A i))} {P : ∀ i, Relation (A i)}
    {L : ∀ i, List (A i)} {s : ∀ i, A i} {r : ∀ i, Labels (A i)}

theorem Shelves.catalog (v : G.Shelves g e R d s L r) (c : ∀ i, Rect.Cover (d i) (R i) (P i)) :
    G.Catalog e (fun i => Rect.book (s i) (d i) (R i) (L i) (r i)) := by
  refine ⟨(v.seeds.size.add v.tiles.size).same (fun _ => (Rect.count_eq ..).symm),
    (v.seeds.bound.add v.volume).mono (by intro i;rw [Rect.volume_eq];exact Nat.le_refl _),
    (fun _ _ => Rect.quiet),?_,?_⟩
  · intro i;exact ⟨_,tall ((c i).rep _) (Nat.le_refl _)⟩
  · intro J H f j a k h
    exact (v.pull a).page k h

theorem rectangles (x : G.Fast (fun i => seq (Rect.raw (g i) (e i)) (R i)))
    (v : G.Count (fun i => Rect.volume (R i))) :
    G.Paid (fun i => seq (Rect.store (g i) (e i)) (R i))
      (fun i => (R i).length + Rect.volume (R i)) := by
  let F := fun i => Rect.raw (g i) (e i)
  let B := fun i => Rect (T i) (A i)
  let K := G.atItem R F
  apply mapAll (A:=B) (L:=R) (code:=F) x (fun i => Rect.store (g i) (e i)) (fun _ => Rect.dim)
  have u := G.item_code R F
  have f : K.Count (fun i => i.x.dim) := (v.pull (G.item_access R F)).mono
    (fun j => QCircuit.dominates Rect.dim j.mem)
  let C := fun j : Item R => fun x => nat (e j.i x)
  have l := pack (A:=fun j : Item R => A j.i) (code:=C) (L:=fun j => j.x.row)
    u.right.left (f.mono (fun _ => Nat.le_add_right ..))
  have y := pack (A:=fun j : Item R => A j.i) (code:=C) (L:=fun j => j.x.col)
    u.right.right (f.mono (fun _ => Nat.le_add_left ..))
  exact (u.left.paid _).pair ((l.le (fun _ => Nat.le_add_right ..)).pair
    (y.le (fun _ => Nat.le_add_left ..)))

end Ctx

end Planar.SCPU
