module
public import Two.Frontier.CreateFace

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Cell

structure Newborn (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (b : I → Bool)
    (l r pr : I → Face) (p : I → Signal) where
  per : Period δ D P
  pos : ∀ i, 1 ≤ m i
  test : Test δ D (fun i => b i=true)
  sig : SignalRead δ D p
  left : PublicView δ D P l
  right : PublicView δ D P r
  prior : PublicView δ D P pr
  low : ∀ i, (l i).signs.Tiny
  high : ∀ i, (r i).signs.Tiny
  lfee : Budget D m (fun i => (l i).book.weight+(l i).sent.size)
  rfee : Budget D m (fun i => (r i).book.weight+(r i).sent.size)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {b : I → Bool} {l r pr : I → Face} {p : I → Signal}
  {m : I → Nat} {z x : I → Site}

def Newborn.atCtx (v : Newborn δ D m P b l r pr p) (s : Access E D e) :
    Newborn δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => b (e j)) (fun j => l (e j))
      (fun j => r (e j)) (fun j => pr (e j)) (fun j => p (e j)) :=
  ⟨v.per.atCtx s,fun _ => v.pos _,v.test.atCtx s,v.sig.atCtx s,v.left.atCtx s,v.right.atCtx s,
    v.prior.atCtx s,fun _ => v.low _,fun _ => v.high _,v.lfee.atCtx s,v.rfee.atCtx s⟩

def Newborn.book (v : Newborn δ D m P b l r pr p) :
    BookBatch δ D m (fun i => ((l i).box (P i) (r i) (pr i)).keys) :=
  BookBatch.ship v.per (α:=fun i => (l i).duo) (β:=fun i => (r i).duo)
    (γ:=fun i => (pr i).duo)
    ((v.left.fresh v.per v.lfee v.pos).1.raiseTo _ (by omega))
    ((v.right.fresh v.per v.rfee v.pos).1.raiseTo _ (by omega))
    v.left.ask.first v.right.ask.first v.right.ask.hi v.prior.ask.first

def Newborn.raw (v : Newborn δ D m P b l r pr p) :
    Interrogate δ D P (fun i => (l i).product (r i)) := v.left.ask.product v.right.ask v.per.pos

def Newborn.fresh (v : Newborn δ D m P b l r pr p) :
    Batch δ D m (fun i => (Site.born (P i) (b i) (l i) (r i) (p i)).onSet) :=
  ((v.sig.active v.test).pulse v.per (f:=fun i => ((l i).product (r i)).duo.f)
    v.raw.lo).adjust (Budget.le v.pos)

def Newborn.hidden (v : Newborn δ D m P b l r pr p)
    (e : ∀ i, x i=Site.beginSite (P i) (b i) (l i) (r i) (pr i) (p i) (z i)) :
    Work δ D m (fun i => Machine.hidden (x i)) := by
  have a := BookBatch.placards v.per v.left v.right v.low v.high v.pos
  have u := v.fresh.raiseTo δ (by omega)
  have c := (v.sig.active v.test).read.weaken v.pos
  have d := (Fast.bitConst (δ:=δ) D false).weaken v.pos
  have f := ((Batch.empty (δ:=δ) D).adjust (Budget.le v.pos)).store
  have h := (a.base.union a.mid).store
  have k := (a.side.union u).store
  refine (c.both (d.both (u.store.both (a.store.both (h.both (k.both f)))))).raiseTo _ (by omega) |>.eq ?_
  intro i
  rw [e]
  rfl

def Newborn.expose (v : Newborn δ D m P b l r pr p)
    (e : ∀ i, x i=Site.beginSite (P i) (b i) (l i) (r i) (pr i) (p i) (z i))
    (ok : ∀ i, (x i).Good (P i) (b i))
    (prior : Query δ D (fun i => (z i).base.light (P i) (b i)))
    (old : Batch δ D m (fun i => (z i).shadow))
    (c : SetRead δ D (fun i => (x i).base.onSet))
    (bound : Word δ D (fun i => tip (P i) (x i).base.duo.f ((x i).base.cap.getD 0))) :
    Work δ D m (fun i => visible (P i) ((x i).face (P i) (b i))) := by
  have f : Interrogate δ D P (fun i => ⟨(x i).base.duo,(x i).base.raw⟩) := by
    simp only [e]; exact v.raw
  have s : SignalRead δ D (fun i => (x i).base.cap) :=
    (v.sig.active v.test).eq (fun i => by rw [e]; rfl)
  have j := s.capFibre v.per (f:=fun i => (x i).base.duo.f) (fun i => (ok i).base.jobs.base) bound
  have y := lampFibre (x:=fun i => (x i).base) v.per f c (b:=fun _ => true)
    (Fast.bitTest (Fast.bitConst _ true)) (fun i => (ok i).base) j
  have a : Interrogate δ D P (fun i => ((x i).face (P i) (b i)).value) :=
    ⟨f.first,f.last,lampFibre (x:=fun i => (x i).base) v.per f c v.test (fun i => (ok i).base) j⟩
  have cut := (s.pulse v.per (f:=fun i => (x i).base.light (P i) true) y.forward).adjust (Budget.le v.pos)
  have signs := freshSigns (w:=fun i => (x i).face (P i) (b i)) v.per v.sig a m v.pos
  apply v.book.save
  intro E k book
  have other := wire_start (x:=fun i => (x i).base) (v:=fun i => (r i).val) (v.per.atCtx k)
    (((v.left.fresh v.per v.lfee v.pos).2.raiseTo _ (by omega)).atCtx k)
    (((v.right.fresh v.per v.rfee v.pos).2.raiseTo _ (by omega)).atCtx k)
    ((old.raiseTo _ (by omega)).atCtx k) book (v.right.ask.atCtx k).mark
    ((cut.raiseTo _ (by omega)).atCtx k)
  apply visibleNew (v.per.atCtx k) (fun i => (ok i).view) (a.atCtx k)
  · simp only [e]; exact book
  · exact other.eq (fun i => by rw [e]; rfl)
  · exact (other.strict (b:=fun i => (z i).base.light (P i) (b i)) (a.atCtx k).extra
      (fun l => prior (k.comp l))).eq (fun i => by simp only [id,e]; rfl)
  · have w (i : I) : ((x i).face (P i) (b i)).signs =
        marksFor (P i) (x i).base.duo.f ((x i).base.light (P i) (b i)) (p i) := by rw [e]; rfl
    simp only [w]
    exact (signs.atCtx k).raiseTo _ (by omega)

def Newborn.start (v : Newborn δ D m P b l r pr p)
    (e : ∀ i, x i=Site.beginSite (P i) (b i) (l i) (r i) (pr i) (p i) (z i))
    (ok : ∀ i, (x i).Good (P i) (b i))
    (prior : Query δ D (fun i => (z i).base.light (P i) (b i)))
    (old : Batch δ D m (fun i => (z i).shadow)) :
    Work δ D m (fun i => packedSite (P i) (b i) (x i)) := by
  have f : Interrogate δ D P (fun i => ⟨(x i).base.duo,(x i).base.raw⟩) := by
    simp only [e]; exact v.raw
  have s : SignalRead δ D (fun i => (x i).base.cap) :=
    (v.sig.active v.test).eq (fun i => by rw [e]; rfl)
  have u := s.threshold f.first
  apply ((v.hidden e).both (u.read.weaken v.pos)).save δ
  intro E r y
  exact ((v.atCtx r).expose e ok (fun k => prior (r.comp k)) (old.atCtx r) y.left.right.right.left
    ⟨y.right,u.small.atCtx r⟩).both ((y.left.raiseTo _ (by omega)).weaken v.pos)

end Two.Machine
