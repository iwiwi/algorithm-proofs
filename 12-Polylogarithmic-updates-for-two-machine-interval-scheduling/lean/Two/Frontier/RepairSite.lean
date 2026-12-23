module
public import Two.Frontier.Attendant

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Change Duo

variable {I : Type} {D : Context I} {m : I → Nat} {P : I → Int} {b : I → Bool}
  {s t : I → Station} {q : I → Toll}

def siteRepair (P : Int) (b : Bool) (s t : Station) (q : Toll) :=
  pair (packedSite P b t.site)
    (message ⟨s.site.face P b,t.site.face P b⟩ (Station.events P b s t q))

/-- Motion of the immediately preceding slot, available from the
previous iteration of the forward pass. -/
structure Preceding (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (b : I → Bool) (s t : I → Station) where
  ask : Query δ D (fun i => (t i).older.base.light (P i) (b i))
  levels : I → Keys
  cost : Batch δ D m levels
  motion : ∀ i, Lifted (P i)
    ⟨(s i).older.base.light (P i) (b i),(t i).older.base.light (P i) (b i)⟩ (levels i)
  peer : ∀ i, Release (P i) (s i).site.sent
    ((s i).site.base.light (P i) (b i)) ((s i).older.base.light (P i) (b i))

def Preceding.atCtx {J : Type} {E : Context J} {e : J → I}
    (v : Preceding δ D m P b s t) (r : Access E D e) :
    Preceding δ E (fun j => m (e j)) (fun j => P (e j))
      (fun j => b (e j)) (fun j => s (e j)) (fun j => t (e j)) :=
  ⟨fun h => v.ask (r.comp h),fun j => v.levels (e j),v.cost.atCtx r,
    fun _ => v.motion _,fun _ => v.peer _⟩

def Attendant.sent (v : Attendant δ D m P b s t q)
    (a : Preceding δ D m P b s t)
    (hot : Batch δ D m (fun i => (Station.events (P i) (b i) (s i) (t i) (q i)).changed))
    (rate : Budget D m (fun i => Station.chargeWindow (P i) (b i) (s i) (t i) (q i))) :
    Batch δ D m (fun i => (t i).site.sent.diff (s i).site.sent) := by
  have z := (v.heat hot).inspect (s:=fun i => (Station.windows (s i) (t i)).map Two.Window.other)
    (g:=fun i => ⟨(s i).older.base.light (P i) (b i),(t i).older.base.light (P i) (b i)⟩)
    (u:=fun i => (s i).site.sent) v.edge.other v.stored.left.left.right.left.right
    a.cost a.ask a.motion a.peer
    (rate.smaller fun i => Nat.le_trans (Nat.le_add_left ..)
      (((v.done i).window (v.per.pos i)).rates (v.per.pos i)).2)
  apply z.eq
  intro i
  obtain ⟨_,_,_,e⟩ := (v.done i).renew
  simp only [Station.flow,Station.windows,map,e]
  rfl

def Attendant.solve (v : Attendant δ D m P b s t q)
    (a : Preceding δ D m P b s t) :
    Work δ D m (fun i => siteRepair (P i) (b i) (s i) (t i) (q i)) := by
  apply v.alarms.save δ
  intro E e hot
  have v : Attendant δ E m P b s t q :=
    ⟨v.toActiveBench.atCtx e,v.extra.atCtx e,v.ready.atCtx e,v.threshold.atCtx e⟩
  have rate : Budget E m (fun i => Station.chargeWindow (P i) (b i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos i)).2.2.2.1)
  have w := v.edge.samples (x:=fun i => Station.flow (P i) (b i) (s i) (t i))
    (u:=fun i => Station.broken (P i) (s i) (t i) (q i))
    (k:=fun i => (Station.events (P i) (b i) (s i) (t i) (q i)).changed)
    v.pair (v.heat hot) v.full.left.right.right rate
  have y := (v.ready.raiseTo δ (by omega)).weaken v.pos
  apply (v.sent (a.atCtx e) hot rate).save δ
  intro F u sent
  have cell := y.atCtx u
  have newSent := Batch.grow (s:=fun i => (s i).site.sent) (t:=fun i => (t i).site.sent)
    (v.stored.left.left.right.left.right.atCtx u)
    (fun i => ((v.done i).notice (v.per.pos i)).sent.2.2) sent
  have out := cell.left.left.both ((cell.left.right.left.both newSent).both cell.left.right.right)
  have display := (out.both (cell.right.left.both (w.atCtx u))).both cell.right.right
  have f := (v.data.atCtx u).store.both (sent.store.both (v.shown.atCtx u).store)
  exact display.both ((v.pair.events.atCtx u).store.both ((hot.atCtx u).store.both f))

def ActiveBench.solve (v : ActiveBench δ D m P b s t q)
    (a : Preceding δ D m P b s t)
    (prev : Batch δ D m (fun i => (t i).older.shadow.diff (s i).older.shadow)) :
    Work δ D m (fun i => siteRepair (P i) (b i) (s i) (t i) (q i)) := by
  apply (v.other prev).save δ
  intro F k extra
  have v := v.atCtx k
  have u := v.cap.threshold v.first.first
  apply ((v.shelf extra).both ((u.read.raiseTo _ (by omega)).weaken v.pos)).save δ
  intro E e h
  exact Attendant.solve ⟨v.atCtx e,extra.atCtx e,h.left,⟨h.right,u.small.atCtx e⟩⟩ (a.atCtx (k.comp e))

end Two.Machine
