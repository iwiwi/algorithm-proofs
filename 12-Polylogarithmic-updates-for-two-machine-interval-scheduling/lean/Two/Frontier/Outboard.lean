module
public import Two.Frontier.Inboard

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Duo Change

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {P : I → Int} {b : I → Bool} {s t : I → Station} {q : I → Toll}
  {a : I → Change Book} {x : I → Change Keys}

def Batch.plainCopy (w : Batch δ D m (fun i => (x i).dst.diff (x i).src))
    (g : ∀ i, (x i).Grows (P i)) :
    Supply δ D m P (fun i => Parcel.bank (x i).src) (fun i => Parcel.bank (x i).dst) (fun _ => 0) :=
  ⟨fun _ => Parcel.kept (g _),fun _ => ⟨_,w,fun _ _ a b => (mem_diff ..).mpr ⟨a,b⟩,
    fun _ _ h => ((mem_diff ..).mp h).1⟩⟩

def BookBatch.allDelta (v : BookBatch δ D m (fun i => BookDelta (a i)))
    (z : SetRead δ D (fun i => (a i).src.all)) (h : ∀ i, Book.Spread (P i) (a i)) :
    Batch δ D m (fun i => (a i).dst.all.diff (a i).src.all) := by
  apply Batch.retain v.all z
  intro i y
  have g : y ∈ (a i).src.base → y ∈ (a i).dst.base := (h i).1.2.2 _
  have f : y ∈ (a i).src.mid → y ∈ (a i).dst.mid := (h i).2.1.2.2 _
  have s : y ∈ (a i).src.endpts → y ∈ (a i).dst.endpts := (h i).2.2.2.2 _
  simp only [Book.all,BookDelta,mem_union,mem_diff]
  grind

def ActiveBench.other (v : ActiveBench δ D m P b s t q)
    (prev : Batch δ D m (fun i => (t i).older.shadow.diff (s i).older.shadow)) :
    Batch δ D m (fun i => (t i).other.diff (s i).other) := by
  have g (i : I) := (v.done i).notice (v.per.pos i)
  have y := Batch.plainCopy (x:=fun i => pairOf (s i) (t i) (fun z => z.older.shadow))
    prev (P:=P) (fun i => (v.done i).shadow)
  have j := Batch.plainCopy (x:=fun i => pairOf (s i) (t i) (fun z => z.level.base))
    v.data.base (P:=P) (fun i => (g i).book.1)
  have k := Batch.plainCopy (x:=fun i => pairOf (s i) (t i) (fun z => z.level.endpts))
    v.data.side (P:=P) (fun i => (g i).book.2.2)
  have endp (f : I → Station) (i : I) :
      ((f i).site.quiet.base.cut (P i))=empty := rfl
  have cut : Batch δ D m (fun i => (t i).site.quiet.base.cut (P i)) :=
    ((Batch.empty D).adjust (Budget.le v.pos)).eq (fun i => (endp t i).symm)
  have z := cut.present (r:=fun i => (s i).site.quiet.base.cut (P i)) (P:=P)
    (fun _ _ m => (not_mem _ m).elim) (fun _ _ m => (not_mem _ m).elim)
  have src := v.right.top.sweep.provide v.left.marked
  have supply : Supply δ D m P (fun i => (s i).road (P i)) (fun i => (t i).road (P i))
      (fun i => 5*(q i).right.changed.size+1) :=
    ((((((src.mix v.right.marked.kept).mix j).mix k).mix y).mix z)).up
      (by intro i; simp only [endp,Keys.empty,Keys.size,List.length_nil]; omega)
  have price : Budget D m (fun i => Station.chargeRoad (P i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos i)).2.2.1)
  have p (i : I) : (t i).other=(s i).other.union ((t i).road (P i)).keys := by
    obtain ⟨_,_,_,w⟩ := (v.done i).renew
    rw [Station.other,Station.road,w]; rfl
  simp only [p]
  exact supply.deposit price (r:=fun i => (s i).other) v.full.left.left.right.left.left
    (fun i => (v.done i).start.wall.fence)

def ActiveBench.allDelta (v : ActiveBench δ D m P b s t q) :
    Batch δ D m (fun i => (t i).level.all.diff (s i).level.all) :=
  v.data.allDelta v.full.left.right.left (P:=P)
    (fun i => ((v.done i).notice (v.per.pos _)).book)

def shelf (P : Int) (b : Bool) (x : Site) :=
  let f := x.face P b
  pair (outer f) (pair f.book.all.index (hidden x))

def ActiveBench.shelf (v : ActiveBench δ D m P b s t q)
    (extra : Batch δ D m (fun i => (t i).other.diff (s i).other)) :
    Work δ D m (fun i => Machine.shelf (P i) (b i) (t i).site) := by
  have g (i : I) := (v.done i).notice (v.per.pos i)
  have y := BookBatch.grow (a:=fun i => pairOf (s i) (t i) Station.level)
    (P:=P) (fun i => (g i).book) v.full.left.left.left v.data
  have k := BookBatch.grow (a:=fun i => pairOf (s i) (t i) (fun z => z.marks.pure))
    (P:=P) (fun i => (g i).signs) v.full.left.left.right.right v.shown
  have w := Batch.grow v.full.left.left.right.left.left (t:=fun i => (t i).other)
    (fun i => (g i).kw.2.2) extra
  have a := Batch.grow v.full.left.right.left (t:=fun i => (t i).level.all)
    (fun i => ((v.done i).window (v.per.pos i)).all.2.2) v.allDelta
  exact (y.both (w.both k)).both (a.both v.hidden)

end Two.Machine
