module
public import Two.Frontier.JourneyEnd
public import Two.Frontier.Directions

@[expose] public section
namespace Two.Machine
open Cell

structure TravelTask where
  a : Walk
  f : Orchard
  valid : a.Valid f

namespace TravelTask

def ctx : Context TravelTask where
  input s := trip s.a s.f
  size s := breadth s.a
  ample s := Nat.le_trans s.valid.ok.ready.large.two (by unfold breadth dimension Walk.dst; omega)

def more (s : TravelTask) := 0<s.a.volume s.f ∧ 0<s.a.src.h

def journey : Journey 0 ctx a f :=
  Journey.ofBytes valid (Poly.size ctx) (Fast.input ctx)

def child (b : Bool) (s : Subtype more) : TravelTask :=
  ⟨s.val.a.kid b,s.val.f.kid b,s.val.valid.kid s.property.2 b⟩

theorem size (b : Bool) (s : Subtype more) :
    ctx.size (child b s)=ctx.size s.val :=
  congrArg (fun n => n+bits s.val.a.w.addr) (dimension_child s.val.a.dst b)

def solve : Work 3 ctx (fun s => s.a.cost s.f) (fun s => shipment s.a s.f) := by
  have y : Test 1 ctx more :=
    (journey.skip.neg.and (journey.nav.terminal.neg.raiseTo 1)).iff
      (fun _ => and_congr Nat.pos_iff_ne_zero.symm Nat.pos_iff_ne_zero.symm)
  apply Work.fork (y.raiseTo 3) (child false) (child true) (size false) (size true)
    (fun s => s.val.a.joinCost s.val.f)
    (fun s => s.val.valid.branch s.property.2 s.property.1)
  · have u := journey.atCtx (Access.reject ctx more)
    apply (u.skip.raiseTo 3).choose
    · intro J E e r h
      exact (((u.atCtx r).calm h).raiseTo 3).weaken (fun i => (e i).val.valid.base)
    intro J E e r h
    have z (i : J) := Nat.pos_of_ne_zero (h i)
    exact (u.atCtx r).leaf z (fun i =>
      Nat.eq_zero_of_not_pos (fun q => (e i).property ⟨z i,q⟩))
  · have z := journey.atCtx (Access.keep ctx more)
    exact (z.children (fun i => i.property.2)).weaken (fun _ => Walk.joinPos ..)
  · have z := journey.atCtx (Access.keep ctx more)
    exact (z.atCtx (Access.plus _ _)).branch (fun i => i.property.1)
      (fun i => i.property.2) (Fast.last _ _)

end TravelTask

def Journey.run {I : Type} {D : Context I} {a : I → Walk} {f : I → Orchard}
    (v : Journey 3 D a f) :
    Work 3 D (fun i => (a i).cost (f i)) (fun i => shipment (a i) (f i)) :=
  TravelTask.solve.fromContext (fun i => ⟨a i,f i,v.valid i⟩) (v.input.raiseTo 3) v.width

end Two.Machine
