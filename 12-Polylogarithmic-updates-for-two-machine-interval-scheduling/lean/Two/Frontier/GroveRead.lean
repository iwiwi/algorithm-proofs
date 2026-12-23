module
public import Two.Frontier.Grove

@[expose] public section
namespace Two.Machine
open Cell Calendar Keys

structure Scheme (D : Context I) (s : I → Dimensions) where
  ok : ∀ i, (s i).Ok
  per : Period 1 D (fun i => (s i).P)
  max : Poly D (fun i => (s i).H)

structure GroveRead (D : Context I) (s : I → Dimensions) (g : I → Grove) where
  scheme : Scheme D s
  good : ∀ i, (g i).Good (s i)
  read : Fast 1 D (fun i => (g i).bytes (s i))

variable {I J : Type} {D : Context I} {E : Context J} {a : J → I}
  {s : I → Dimensions} {g : I → Grove} {t : I → Tape} {e : I → Edit}

def Scheme.atCtx (v : Scheme D s) (r : Access E D a) : Scheme E (fun i => s (a i)) :=
  ⟨fun _ => v.ok _,v.per.atCtx r,v.max.atCtx r⟩

def Scheme.nav (v : Scheme D s) (r : TapeRead 1 D (fun i => (s i).P) t)
    : Nav 2 D (fun i => (s i).zone (t i)) := by
  have x := Word.int (δ:=2) D 0
  refine ⟨fun i => (v.ok i).zone (r.ok i),v.max.add v.per.read.small,?_⟩
  exact ((v.per.read.read.raiseTo 2).both v.per.levels.read).both
    ((x.read.both (SignalRead.constant x).read).both (r.read.raiseTo 2))

def GroveRead.atCtx (v : GroveRead D s g) (r : Access E D a) :
    GroveRead E (fun i => s (a i)) (fun i => g (a i)) :=
  ⟨v.scheme.atCtx r,fun _ => v.good _,v.read.atCtx r⟩

def GroveRead.tape (v : GroveRead D s g) :
    TapeRead 1 D (fun i => (s i).P) (fun i => (g i).tape) :=
  ⟨v.scheme.per,fun i => (v.good i).tape,v.read.left⟩

theorem GroveRead.size (v : GroveRead D s g) : Poly D (fun i => (g i).agenda.len) :=
  v.scheme.max.mono (fun i => (v.good i).clean.crown.loc.live.short)

def GroveRead.state (v : GroveRead D s g) :
    Canopy 1 D (fun i => (g i).zone (s i)) (fun i => (g i).agenda) (fun i => (g i).frames) :=
  ⟨fun i => (v.good i).clean,v.scheme.per,v.scheme.per.depth,v.size,v.read.right.right⟩

def GroveRead.clock (v : GroveRead D s g) : Word 1 D (fun i => (g i).agenda.len) := by
  have e (i : I) : (g i).agenda.len=(g i).time.length+1 := Calendar.length _
  have z : Word 1 D (fun i => (g i).time.length) :=
    ⟨v.read.right.left.left,Short.nat (v.size.mono (fun i => by rw [e]; omega))⟩
  exact z.succ.eq (by intro i; rw [e])

def GroveRead.counter (v : GroveRead D s g) :
    Fast 1 D (fun i => Machine.counter (tick (g i).time)) := by
  apply carryFast v.scheme.max v.read.right.left
  · intro i
    have b := (v.good i).clean.crown.loc.live.short
    rw [Grove.agenda,Calendar.length] at b
    exact Nat.le_trans (Nat.le_succ _) b
  intro i x h
  exact Nat.le_trans (Nat.le_of_lt (Calendar.rank h)) (Nat.le_trans (Nat.le_succ _) (v.good i).clock.lo)

def GroveRead.answer (v : GroveRead D s g) :
    Word 3 D (fun i => (g i).tape.report (s i).P) := by
  have a := v.state.column.answer v.clock (fun _ => Nat.le_refl _) (Word.int D 0)
  have p := v.scheme.per.read.raiseTo 3
  apply ((Word.int D 0).sub ((a.lo.div p).add (a.mark.div p))).toNat.eq
  intro i
  have k := (v.good i).clean.crown.exact
  let r := ((g i).frames.showTo ((g i).zone (s i))).last (g i).agenda
  have h : r.duo.f=first (s i).P ((g i).tape.jobs (s i).P) := by
    rw [show r.duo=_ from k.1]; exact congrArg (first _) (v.good i).tape.whole
  have j : r.val=second (s i).P ((g i).tape.jobs (s i).P) 0 := by
    rw [show r.val=_ from k.2]
    exact congrArg (fun x => second _ x 0) (v.good i).tape.whole
  change ((0-(r.duo.f 0/(s i).P+r.val 0/(s i).P)).toNat:Int)=_
  rw [h,j,Int.zero_sub]; rfl

end Two.Machine
