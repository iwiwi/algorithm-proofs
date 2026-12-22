module
public import Planar.SExtend
public import Planar.QAssemble

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QSettle QFast Credit
open scoped Classical

structure Deck where
  b : Pane
  C : Division b.p
  a : ∀ i, Atlas (C.child i)
  names : ∀ i x, (a i).v x = b.a.v ((C.atChild i).v x)
  tag : C.I → Nat
  children : List C.I
  perm : children.Perm C.idx.list
  loc : b.p.V → C.I
  hit : ∀ x, ∃ y, (C.atChild (loc x)).v y = x
  inj : ∀ i j, tag i = tag j → i = j
  fee : Nat
  bd : Bounded b.p fee b.w

namespace Deck
variable (d : Deck)

noncomputable abbrev child (i : d.C.I) : Pane :=
  ⟨d.C.child i,d.a i,d.b.pad,d.b.cap,(d.C.atChild i).code d.b.c,
    d.C.localPrice d.fee d.b.w i⟩

abbrev link (i : d.C.I) := (d.C.atChild i).v
abbrev V := d.b.p.V

/-- Extension outside the chart is immaterial. A probe always supplies
    actual endpoints. -/
noncomputable def price (i : d.C.I) (x y : d.V) :=
  if h : ∃ z, d.link i z = x then
    if k : ∃ v, d.link i v = y then (d.child i).cost h.choose k.choose else 0
  else 0

theorem local_price (i : d.C.I) (x y : d.C.V i) :
    d.price i (d.link i x) (d.link i y) = (d.child i).cost x y := by
  have h : ∃ z, d.link i z = d.link i x := ⟨_,rfl⟩
  have k : ∃ v, d.link i v = d.link i y := ⟨_,rfl⟩
  rw [price,dite_eq_left h,dite_eq_left k,(d.C.atChild i).unique _ _ h.choose_spec,
    (d.C.atChild i).unique _ _ k.choose_spec]

noncomputable def table (S : d.V → Prop) := d.C.encodedTable d.b.c S d.fee d.b.w

theorem exact (S : d.V → Prop) {x y} (a : d.C.visible S x) (b : d.C.visible S y) :
    Exact (d.C.union S) (d.table S) x y (some (d.b.cost x y)) :=
  (d.C.encoded d.b.c S d.fee d.b.w).correct d.bd a b

def shows (S A : d.V → Prop) (i : d.C.I) (x y : d.V) :=
  ∃ u v, d.link i u = x ∧ d.link i v = y ∧
    d.C.targets S A i u ∧ d.C.targets S A i v

noncomputable def network (S A : d.V → Prop) (base : d.V → Nat → Prop) : Problem d.V (d.C.Arc S) :=
  ⟨d.C.union S,d.table S,A,base⟩

theorem relation (S A : d.V → Prop) (base : d.V → Nat → Prop) (x y : d.V) (z : Nat) :
    (∃ i, d.shows S A i x y ∧ d.price i x y = z) ↔ Arc (d.network S A base) x y z := by
  constructor
  · rintro ⟨i,⟨u,v,rfl,rfl,⟨a,b⟩,c,e⟩,rfl⟩
    exact ⟨b,e,⟨i,u,v,a,c⟩,rfl,rfl,(d.local_price ..).symm⟩
  · rintro ⟨a,b,e,rfl,rfl,rfl⟩
    exact ⟨_,⟨e.x,e.y,rfl,rfl,⟨e.a,a⟩,e.b,b⟩,d.local_price ..⟩

end Deck

structure Crop (d : Deck) (S A : d.V → Prop) where
  ids : List d.C.I
  rows : ∀ i, List (d.C.V i)
  extra : ∀ i, List (d.C.V i)
  has : ∀ i x, x ∈ rows i ++ extra i ↔ d.C.targets S A i x
  marks : ∀ i x, x ∈ rows i → (d.C.child i).active x
  listed : ∀ i x, d.C.targets S A i x → i ∈ ids

namespace Crop
variable {d : Deck} {S A : d.V → Prop} (b : Crop d S A)

noncomputable def piece (i : d.C.I) :=
  ((d.child i).full (b.rows i) (b.extra i)).map (Rect.push (d.link i) (fun _ => i))

noncomputable def rects := b.ids.flatMap b.piece
def work := b.ids.length + total (fun i => (b.rows i).length) b.ids

theorem ok (i : d.C.I) :
    Rect.Tiling d.price (b.piece i) (fun j x y => i = j ∧ d.shows S A i x y) := by
  apply (((d.child i).complete (b.rows i) (b.extra i) (b.marks i)).push
    (d.link i) (fun _ => i) d.price (fun _ _ _ _ => d.local_price ..)).change
  intro j x y
  simp only [Deck.shows,b.has]
  constructor
  · rintro ⟨_,v,w,e,h,t,q⟩;exact ⟨e,v,w,h,t,q⟩
  · rintro ⟨e,v,w,h,t,q⟩;exact ⟨(),v,w,e,h,t,q⟩

theorem tiled : Rect.Tiling d.price b.rects (d.shows S A) := by
  apply (Rect.Tiling.join (L:=b.ids) (fun i _ => b.ok i)).change
  intro i x y
  constructor
  · rintro ⟨_,_,rfl,q⟩;exact q
  · intro h;obtain ⟨u,v,r,s,t,k⟩ := h
    exact ⟨i,b.listed _ _ t,rfl,u,v,r,s,t,k⟩

theorem covers (base : d.V → Nat → Prop) :
    Rect.Cover d.price b.rects (Arc (d.network S A base)) := by
  exact ⟨b.tiled.ok,fun x y z => (b.tiled.cover.edges ..).trans (d.relation ..)⟩

end Crop
end Planar.SCPU
