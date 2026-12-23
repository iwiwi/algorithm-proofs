module
public import Two.Frontier.Packing

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Cell

/-- An available child with its old and new lookup records and certificate
for making all batch reads at the current bill. -/
structure Channel (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (w : I → Change Face) (q : I → Notice) where
  start : PublicView δ D P (fun i => (w i).src)
  stop : PublicView δ D P (fun i => (w i).dst)
  low : PulseFlow δ D m P (fun i => (w i).map Face.duo) (fun i => (q i).cuts)
  top : Rises δ D m P (fun i => (w i).map Face.val) (fun i => (q i).changed)
  data : Books δ D m P (fun i => (w i).map Face.book)
  marked : Register δ D m P (fun i => (w i).map Face.sent)
  tags : Signs δ D m P (fun i => (w i).map Face.signs)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n : I → Nat} {P : I → Int} {w : I → Change Face} {q : I → Notice}

def Channel.atCtx (v : Channel δ D m P w q) (r : Access E D e) :
    Channel δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => w (e j)) (fun j => q (e j)) :=
  ⟨v.start.atCtx r,v.stop.atCtx r,v.low.atCtx r,v.top.atCtx r,
    v.data.atCtx r,v.marked.atCtx r,v.tags.atCtx r⟩

def Channel.unpack (p : Period δ D P)
    (h : ∀ i, Notice.Sound (P i) (w i) (q i))
    (a : PublicView δ D P (fun i => (w i).src))
    (b : PublicView δ D P (fun i => (w i).dst))
    (c : Fast δ D (fun i => message (w i) (q i)))
    (k : Budget D m (fun i => reportFee (w i) (q i))) (z : ∀ i, 1 ≤ m i) :
    Channel δ D m P w q := by
  have u := BookBatch.list p c.left (fun i => (h i).first.safe)
    (k.smaller (by intro i; unfold reportFee; omega)) z
  have y := p.list (s:=fun i => (q i).changed) c.right.left (fun i => (h i).last.safe)
    (k.smaller (by intro i; unfold reportFee; omega)) z
  have t := c.right.right
  have f : Books δ D m P (fun i => (w i).map Face.book) :=
    packBooks (fun i => (h i).book) a.book b.book
      (BookBatch.list p t.left (deltaInside fun i => (h i).book)
        (k.smaller (by intro i; simp only [reportFee,BookGrowth,map]; omega)) z)
  have g : Books δ D m P (fun i => (w i).map (fun t => t.signs.pure)) := by
    have d (i : I) : Book.Spread (P i) ((w i).map (fun t => t.signs.pure)) := (h i).signs
    exact packBooks d a.signs b.signs
      (BookBatch.list p t.right.right (deltaInside d)
        (k.smaller (by intro i; simp only [reportFee,BookGrowth,map]; omega)) z)
  have j := p.list (s:=fun i => ((w i).dst.sent.diff (w i).src.sent)) t.right.left
    (fun i => (h i).sent.2.1.diff _) (k.smaller (by intro i; unfold reportFee; omega)) z
  exact ⟨a,b,⟨p,⟨⟨a.ask.first,b.ask.first⟩,⟨a.ask.last,b.ask.last⟩⟩,fun i => (h i).first,u⟩,
    ⟨p,⟨a.ask.extra,b.ask.extra⟩,y,fun i => (h i).last⟩,f,
    ⟨fun i => (h i).sent,a.sent,b.sent,j⟩,⟨g.base,g.mid,g.side⟩⟩

theorem messageBound {P : Int} {b : Bool} {s t : Station} {q : Toll}
    (hp : 0<P) (v : Station.Step P b s t q) :
    reportFee ⟨s.site.face P b,t.site.face P b⟩ (Station.events P b s t q) ≤
    Station.total P b s t q := by
  have w := v.volume hp
  simp only [Station.news,Station.events,reportFee,Station.other,Station.marks,Station.level,
    Face.book,Site.face] at w ⊢
  omega

theorem unchangedFee (s : Face) : reportFee (same s) Notice.quiet = 0 := by
  have q (k : Keys) : k.diff k=empty := by ext; simp
  simp [reportFee,BookGrowth,BookDelta,same,Notice.quiet,Book.blank,Book.weight,q,
    Keys.size,Keys.empty]

end Two.Machine
