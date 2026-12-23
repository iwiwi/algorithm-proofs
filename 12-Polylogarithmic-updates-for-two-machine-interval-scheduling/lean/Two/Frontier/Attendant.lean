module
public import Two.Frontier.Outboard

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Duo Change

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {P : I → Int} {b : I → Bool} {s t : I → Station} {q : I → Toll}
  {x : I → Lamp}

def lampFibre (p : Period δ D P) (a : Interrogate δ D P (fun i => ⟨(x i).duo,(x i).raw⟩))
    (k : SetRead δ D (fun i => (x i).onSet)) (h : Test δ D (fun i => b i=true))
    (g : ∀ i, (x i).Ok (P i))
    (c : Fibre δ D P (fun i => clamp (P i) (x i).duo.f (x i).cap)) :
    Fibre δ D P (fun i => (x i).light (P i) (b i)) := by
  have v := modeFibre p (a:=fun i => (x i).duo) (fun _ => (g _).jobs) a.first a.last k
  have y := c.compose p.pos (a.extra.maximum p.pos v)
  exact Fibre.choose h y a.extra

structure Attendant (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (b : I → Bool)
    (s t : I → Station) (q : I → Toll) extends ActiveBench δ D m P b s t q where
  extra : Batch δ D m (fun i => (t i).other.diff (s i).other)
  ready : Fast δ D (fun i => shelf (P i) (b i) (t i).site)
  threshold : Word δ D (fun i => tip (P i) (s i).site.base.duo.f ((s i).site.base.cap.getD 0))

def Attendant.lightBefore (v : Attendant δ D m P b s t q) {tag : I → Bool}
    (h : Test δ D (fun i => tag i=true)) :
    Fibre δ D P (fun i => (s i).site.base.light (P i) (tag i)) :=
  lampFibre (x:=fun i => (s i).site.base) v.per v.first v.stored.right.right.right.left h
    (fun i => (v.done i).start.own.base)
    (v.cap.capFibre v.per (fun i => (v.done i).start.own.base.jobs.base) v.threshold)

def Attendant.lightAfter (v : Attendant δ D m P b s t q) {tag : I → Bool}
    (h : Test δ D (fun i => tag i=true)) :
    Fibre δ D P (fun i => (t i).site.base.light (P i) (tag i)) := by
  apply lampFibre (x:=fun i => (t i).site.base) v.per v.last v.ready.right.right.right.right.left h
    (fun i => (v.done i).stop.own.base)
  simp only [fun i => ((v.done i).raised (v.per.pos _)).blank,clamp]
  exact Fibre.identity v.per.pos

def Attendant.active (v : Attendant δ D m P b s t q) :
    Register δ D m P (fun i => ⟨(s i).active,(t i).active⟩) :=
  ⟨fun i => ((v.done i).raised (v.per.pos _)).onSet,v.stored.right.right.right.left,
    v.ready.right.right.right.right.left,v.added⟩

def Attendant.held (v : Attendant δ D m P b s t q) :
    Register δ D m P (fun i => ⟨(s i).site.base.held,(t i).site.base.held⟩) :=
  let a := v.stored.right.right.right.right.right.left
  ⟨fun i => ((v.done i).raised (v.per.pos _)).held,a,
    v.ready.right.right.right.right.right.right.left,Batch.unionChange v.raw.base v.raw.mid (a.raiseTo _ (by omega))⟩

def Attendant.margin (v : Attendant δ D m P b s t q) :
    Register δ D m P (fun i => ⟨(s i).site.base.margin,(t i).site.base.margin⟩) :=
  let a := v.stored.right.right.right.right.right.right.left
  ⟨fun i => ((v.done i).raised (v.per.pos _)).margin,a,
    v.ready.right.right.right.right.right.right.right.left,Batch.unionChange v.raw.side v.added (a.raiseTo _ (by omega))⟩

def Attendant.edge (v : Attendant δ D m P b s t q) :
    RecordChange δ D m P (fun i => Station.windows (s i) (t i)) := by
  have n (i : I) := (v.done i).window (v.per.pos _)
  exact ⟨packBooks (fun i => (n i).ordinary) v.stored.left.left.left v.ready.left.left v.data,
    ⟨fun i => (n i).all,v.stored.left.right.left,v.ready.right.left,v.allDelta⟩,
    ⟨fun i => (n i).marked,v.stored.left.left.right.left.left,v.ready.left.right.left,
      v.extra⟩⟩

def Attendant.gains (v : Attendant δ D m P b s t q) :
    Batch δ D m (fun i => Lamp.changes (P i) (s i).site.base (t i).site.base
      (Station.broken (P i) (s i) (t i) (q i))
      (Station.oldLevels (P i) (s i) (t i) (q i))) := by
  have c : Budget D m (fun i => Station.chargeAct (P i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos i)).2.2.2.2.1)
  have y : Budget D m (fun i => Station.chargeChange (P i) (s i) (t i) (q i)) :=
    v.pay.smaller (fun i => ((v.done i).bounds (v.per.pos i)).2.2.2.2.2.1)
  have l := sidesRead (x:=fun i => (s i).site.base) (y:=fun i => (t i).site.base)
    (k:=fun i => Station.oldLevels (P i) (s i) (t i) (q i))
    (fun i => (v.done i).raised (v.per.pos i)) v.pair v.active c
  exact maxRead v.rise l v.held v.margin y

def Attendant.alarms (v : Attendant δ D m P b s t q) :
    Batch δ D m (fun i => (Station.events (P i) (b i) (s i) (t i) (q i)).changed) := by
  have flag : Test δ D (fun _ => true=true) := Fast.bitTest (Fast.bitConst _ true)
  have g : Fibre δ D P (fun i => (s i).site.base.light (P i) true) := v.lightBefore (tag:=fun _ => true) flag
  have a := (v.cap.pulse (f:=fun i => (s i).site.base.light (P i) true) v.per g.forward).adjust (Budget.le v.pos)
  have z : Fibre δ D P (fun i => (t i).site.base.light (P i) true) := v.lightAfter (tag:=fun _ => true) flag
  have t₀ := ((a.raiseTo _ (by omega)).union v.gains).strict (a:=fun i => (s i).site.base.light (P i) true)
    (b:=fun i => (t i).site.base.light (P i) true) g z.forward
  refine (v.test.raiseTo δ (by omega)).batch v.per (fun i => ((v.done i).notice (v.per.pos i)).last.safe)
    (v.pay.smaller ?_) v.pos ?_ ?_
  · intro i
    have := (v.done i).volume (v.per.pos i)
    omega
  · intro J E e r h
    exact (t₀.atCtx r).eq (by intro i; simp only [Station.events,Lamp.alarms,h,ite_true]; rfl)
  · intro J E e r h
    exact (v.rise.hot.atCtx r).eq (by intro i; simp only [Station.events,Lamp.alarms,
      ite_eq_right (h i)])

def Attendant.heat (v : Attendant δ D m P b s t q)
    (hot : Batch δ D m (fun i => (Station.events (P i) (b i) (s i) (t i) (q i)).changed)) :
    Rises δ D m P (fun i => (Station.flow (P i) (b i) (s i) (t i)).map Triple.mark)
      (fun i => (Station.events (P i) (b i) (s i) (t i) (q i)).changed) :=
  ⟨v.per,⟨v.lightBefore v.test,v.lightAfter v.test⟩,
    hot,fun i => ((v.done i).window (v.per.pos _)).last⟩

end Two.Machine
