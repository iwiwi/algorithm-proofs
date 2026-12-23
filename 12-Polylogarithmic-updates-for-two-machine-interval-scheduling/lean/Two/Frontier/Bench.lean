module
public import Two.Frontier.Channel

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Cell

def pairOf {α β : Type} (s t : α) (f : α → β) : Change β := ⟨f s,f t⟩

structure Bench (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (b : I → Bool)
    (s t : I → Station) (q : I → Toll) where
  per : Period δ D P
  test : Test δ D (fun i => b i=true)
  stored : Fast δ D (fun i => packedSite (P i) (b i) (s i).site)
  short : ∀ i, clean (P i) (s i).site.base.cap
  done : ∀ i, Station.Step (P i) (b i) (s i) (t i) (q i)
  pay : Budget D m (fun i => Station.total (P i) (b i) (s i) (t i) (q i))
  left : Channel δ D m P (fun i => pairOf (s i) (t i) Station.left) (fun i => (q i).left)
  right : Channel δ D m P (fun i => pairOf (s i) (t i) Station.right) (fun i => (q i).right)
  prior : Channel δ D m P (fun i => pairOf (s i) (t i) Station.prior) (fun i => (q i).prior)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {P : I → Int} {b : I → Bool} {s t : I → Station} {q : I → Toll}

def Bench.atCtx (v : Bench δ D m P b s t q) (r : Access E D e) :
    Bench δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => b (e j))
      (fun j => s (e j)) (fun j => t (e j)) (fun j => q (e j)) :=
  ⟨v.per.atCtx r,v.test.atCtx r,v.stored.atCtx r,fun _ => v.short _,fun _ => v.done _,
    v.pay.atCtx r,v.left.atCtx r,v.right.atCtx r,v.prior.atCtx r⟩

theorem Bench.pos (v : Bench δ D m P b s t q) : ∀ i, 1 ≤ m i :=
  v.left.low.events.base.pos

def Bench.full (v : Bench δ D m P b s t q) :
    Fast δ D (fun i => packedSite (P i) (b i) (s i).site) :=
  v.stored.raiseTo _ (by omega)

def Bench.cap (v : Bench δ D m P b s t q) :
    SignalRead δ D (fun i => (s i).site.base.cap) :=
  SignalRead.ofRead v.per v.short v.stored.right.left

def Bench.first (v : Bench δ D m P b s t q) :
    Interrogate δ D P (fun i => ⟨(s i).site.base.duo,(s i).site.base.raw⟩) := by
  have a (i : I) : Triple.mk (s i).site.base.duo (s i).site.base.raw =
      ((s i).left.product (s i).right) := by
    rw [(v.done i).start.fits.duo,(v.done i).start.fits.raw]
  rw [funext a]; exact v.left.start.ask.product v.right.start.ask v.per.pos

def Bench.last (v : Bench δ D m P b s t q) :
    Interrogate δ D P (fun i => ⟨(t i).site.base.duo,(t i).site.base.raw⟩) := by
  have a (i : I) : Triple.mk (t i).site.base.duo (t i).site.base.raw =
      ((t i).left.product (t i).right) := by
    rw [(v.done i).stop.fits.duo,(v.done i).stop.fits.raw]
  rw [funext a]; exact v.left.stop.ask.product v.right.stop.ask v.per.pos

def Bench.pair (v : Bench δ D m P b s t q) :
    PulseFlow δ D m P (fun i => ⟨(s i).site.base.duo,(t i).site.base.duo⟩)
      (fun i => Station.broken (P i) (s i) (t i) (q i)) := by
  refine ⟨v.per,⟨⟨v.first.first,v.last.first⟩,⟨v.first.last,v.last.last⟩⟩,
    fun i => ((v.done i).raised (v.per.pos _)).duo,?_⟩
  exact BookBatch.ship (α:=fun i => (s i).left.duo) (β:=fun i => (s i).right.duo)
    (γ:=fun i => (t i).right.duo) v.per v.left.low.events v.right.low.events
    v.left.start.ask.first v.right.start.ask.first v.right.start.ask.hi v.right.stop.ask.first

def Bench.rise (v : Bench δ D m P b s t q) :
    Rises δ D m P (fun i => ⟨(s i).site.base.raw,(t i).site.base.raw⟩)
      (fun i => Station.oldLevels (P i) (s i) (t i) (q i)) :=
  ⟨v.per,⟨v.first.extra,v.last.extra⟩,v.right.top.hot.union
    (v.left.top.hot.transmit v.per (f:=fun i => (s i).right.val)
      v.right.start.ask.mark),
    fun i => ((v.done i).raised (v.per.pos _)).raw⟩

def Bench.data (v : Bench δ D m P b s t q) :
    BookBatch δ D m (fun i => BookDelta (pairOf (s i) (t i) Station.level)) := by
  have u := Books.transfer v.left.low v.right.low v.prior.low v.left.data v.right.data
  have a : Budget D m (fun i => Station.chargeLink (P i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos _)).1)
  have h (i : I) : (t i).level = (s i).level.feed ((t i).link (P i)) := by
    obtain ⟨_,_,_,k⟩ := (v.done i).renew
    rw [Station.level,k]; rfl
  simp only [pairOf,h]
  exact u.deposit a (unpack v.full.left.left.left) (fun i => (v.done i).start.wall.data)

def Bench.raw (v : Bench δ D m P b s t q) :
    BookBatch δ D m (fun i => BookDelta (pairOf (s i) (t i) (fun z => z.raw.pure))) := by
  have u := Signs.transfer v.left.low v.right.low v.right.top.sweep v.left.tags v.right.tags
  have a : Budget D m (fun i => Station.chargeSigns (P i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos _)).2.1)
  have h (i : I) : (t i).raw.pure = (s i).raw.pure.feed ((t i).tags (P i)) := by
    obtain ⟨_,_,_,k⟩ := (v.done i).renew
    rw [Station.raw,k]; rfl
  simp only [pairOf,h]
  exact u.deposit a (unpack v.full.right.right.right.right.left) (fun i => (v.done i).start.fits.signs)

end Two.Machine
