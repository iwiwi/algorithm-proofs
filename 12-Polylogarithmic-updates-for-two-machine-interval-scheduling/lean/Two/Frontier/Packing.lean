module
public import Two.Frontier.SignalCode

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Duo Change

def catalog (s : Book) : Cell :=
  pair s.base.index (pair s.mid.index s.endpts.index)

def signList (s : Marks) := catalog s.pure

def outer (z : Face) : Cell :=
  pair (catalog z.book) (pair z.kw.index (signList z.signs))

def visible (P : Int) (x : Face) : Cell :=
  pair (pair (catalog x.book) (pair (pair x.kw.index x.sent.index) (signList x.signs)))
    (pair x.book.all.index (x.edge.moves P x.value))

def hidden (x : Site) : Cell :=
  pair (beacon x.base.cap) (pair (bit x.mature) (pair x.base.onSet.index
    (pair (signList x.base.seen) (pair x.base.held.index (pair x.base.margin.index x.shadow.index)))))

def packedSite (P : Int) (b : Bool) (x : Site) : Cell :=
  pair (visible P (x.face P b)) (hidden x)

def faceDelta (w : Change Face) : Cell :=
  pair (catalog (BookDelta (w.map Face.book)))
    (pair (w.dst.sent.diff w.src.sent).index
      (catalog (BookDelta (w.map (fun x => x.signs.pure)))))

def message (w : Change Face) (x : Notice) : Cell :=
  pair (catalog x.cuts) (pair x.changed.index (faceDelta w))

def reportFee (w : Change Face) (x : Notice) :=
  x.cuts.weight+x.changed.size+BookGrowth w.src.book w.dst.book+
    (w.dst.sent.diff w.src.sent).size+BookGrowth w.src.signs.pure w.dst.signs.pure

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n : I → Nat} {P : I → Int} {s : I → Book} {a : I → Change Book}
  {x : I → Face} {w : I → Change Face} {u : I → Notice}

def BookBatch.raiseTo (v : BookBatch δ D m s) (j : Nat) (le : δ ≤ j := by decide) :
    BookBatch j D m s := ⟨v.base.raiseTo j le,v.mid.raiseTo j le,v.side.raiseTo j le⟩

def BookBatch.atCtx (v : BookBatch δ D m s) (r : Access E D e) :
    BookBatch δ E (fun j => m (e j)) (fun j => s (e j)) :=
  ⟨v.base.atCtx r,v.mid.atCtx r,v.side.atCtx r⟩

def BookBatch.adjust (v : BookBatch δ D m s) (r : Budget D n m) :
    BookBatch δ D n s :=
  ⟨v.base.adjust r,v.mid.adjust r,v.side.adjust r⟩

def BookBatch.store (v : BookBatch δ D m s) : Work δ D m (fun i => catalog (s i)) :=
  v.base.store.both (v.mid.store.both v.side.store)

def unpack (v : Fast δ D (fun i => catalog (s i))) : BookStores δ D s :=
  ⟨v.left,v.right.left,v.right.right⟩

def BookBatch.list (p : Period δ D P) (v : Fast δ D (fun i => catalog (s i)))
    (h : ∀ i, (s i).Valid (P i)) (a : Budget D m (fun i => (s i).weight)) (z : ∀ i, 1 ≤ m i) :
    BookBatch δ D m s :=
  ⟨p.list (unpack v).1 (fun _ => (h _).1) (a.smaller (by intro i; unfold Book.weight; omega)) z,
   p.list (unpack v).2.1 (fun _ => (h _).2.1) (a.smaller (by intro i; unfold Book.weight; omega)) z,
   p.list (unpack v).2.2 (fun _ => (h _).2.2) (a.smaller (by intro i; unfold Book.weight; omega)) z⟩

def BookBatch.grow (w : ∀ i, Book.Spread (P i) (a i))
    (z : Fast δ D (fun i => catalog (a i).src))
    (q : BookBatch δ D m (fun i => BookDelta (a i))) :
    Work δ D m (fun i => catalog (a i).dst) :=
  (Batch.grow (unpack z).1 (fun _ => (w _).1.2.2) q.base).both
    ((Batch.grow (unpack z).2.1 (fun _ => (w _).2.1.2.2) q.mid).both
      (Batch.grow (unpack z).2.2 (fun _ => (w _).2.2.2.2) q.side))

def packBooks (w : ∀ i, Book.Spread (P i) (a i))
    (z : Fast δ D (fun i => catalog (a i).src)) (y : Fast δ D (fun i => catalog (a i).dst))
    (q : BookBatch δ D m (fun i => BookDelta (a i))) : Books δ D m P a :=
  ⟨⟨fun _ => (w _).1,(unpack z).1,(unpack y).1,q.base⟩,
    ⟨fun _ => (w _).2.1,(unpack z).2.1,(unpack y).2.1,q.mid⟩,
    ⟨fun _ => (w _).2.2,(unpack z).2.2,(unpack y).2.2,q.side⟩⟩

theorem deltaInside (z : ∀ i, Book.Spread (P i) (a i)) :
    ∀ i, (BookDelta (a i)).Valid (P i) :=
  fun i => ⟨(z i).1.2.1.diff _,(z i).2.1.2.1.diff _,(z i).2.2.2.1.diff _⟩

structure PublicView (δ : Nat) (D : Context I) (P : I → Int) (x : I → Face) where
  good : ∀ i, (x i).Good (P i)
  cell : Fast δ D (fun i => visible (P i) (x i))
  ask : Interrogate δ D P (fun i => (x i).value)

def PublicView.atCtx (v : PublicView δ D P x) (r : Access E D e) :
    PublicView δ E (fun j => P (e j)) (fun j => x (e j)) :=
  ⟨fun _ => v.good _,v.cell.atCtx r,v.ask.atCtx r⟩

def PublicView.book (v : PublicView δ D P x) :
    Fast δ D (fun i => catalog (x i).book) := v.cell.left.left

def PublicView.sent (v : PublicView δ D P x) :
    SetRead δ D (fun i => (x i).sent) := v.cell.left.right.left.right

def PublicView.signs (v : PublicView δ D P x) :
    Fast δ D (fun i => signList (x i).signs) := v.cell.left.right.right

def PublicView.fresh (p : Period δ D P) (v : PublicView δ D P x)
    (bound : Budget D m (fun i => (x i).book.weight+(x i).sent.size))
    (pos : ∀ i, 1 ≤ m i) :
    BookBatch δ D m (fun i => (x i).book) × Batch δ D m (fun i => (x i).sent) :=
  ⟨BookBatch.list p v.book (fun _ => (v.good _).inside.1)
    (bound.smaller (fun _ => Nat.le_add_right ..)) pos,
    p.list v.sent (fun _ => (v.good _).insideSent)
      (bound.smaller (fun _ => Nat.le_add_left ..)) pos⟩

def BookBatch.save {f : I → Cell} (v : BookBatch δ D m s)
    (cont : ∀ {E : Context I}, Access E D id → BookBatch δ E m s → Work δ E m f) :
    Work δ D m f := by
  apply v.base.save δ
  intro F a x
  apply (v.mid.atCtx a).save δ
  intro G b y
  apply (v.side.atCtx (a.comp b)).save δ
  intro H c z
  exact cont ((a.comp b).comp c) ⟨x.atCtx (b.comp c),y.atCtx c,z⟩

end Two.Machine
