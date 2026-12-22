module
public import Reach.Evaluation

@[expose] public section

/-! Every served edit has a metered forest of actual signed repairs.
A question imports the existing directory and pays no compression charge.
The provider and the creation of the panel geometry remain external. -/
namespace Reach.Pairs
open Thirds Tape Flux Ports Model Cost
variable {n k j t r h i : Nat} {X Y : Graph n} {a : Atlas X} {b : Atlas Y}

def WrittenIndex (x : Index a) (fromBank : Cache) (time scans : Nat) :=
  ∃ work, Executed (centerName n) x.root fromBank a.groups x.logbook x.bank x.bytes work time scans

theorem WrittenIndex.bill {x : Index a} {old : Cache} (z : WrittenIndex x old t i) :
    t+i ≤ multiplier n * t := by
  obtain ⟨_,e⟩ := z
  rw [multiplier,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left e.cost _

theorem cold_written {x : Index a} (q : x.Rebuilt t) :
    ∃ i, WrittenIndex x EmptyCache t i := by
  obtain ⟨_,_,w,c⟩ := q
  obtain ⟨i,e⟩ := c.executed
  exact ⟨i,w,e⟩

def UpdateRun (x : Index a) (y : Index b) (k time scans : Nat) :=
  (x.Shift y k time ∧ WrittenIndex y x.bank time scans) ∨
  (radius (6*n) < x.age+3*k ∧ y.Rebuilt time ∧ WrittenIndex y EmptyCache time scans)

theorem updated {x : Index a} {y : Index b} (z : rebuildOrUpdate x y k t) :
    ∃ i, UpdateRun x y k t i := by
  rcases z with q|⟨l,q⟩
  · obtain ⟨w,c⟩ := q.2.2.1
    obtain ⟨i,e⟩ := c.executed
    exact ⟨_,.inl ⟨q,w,e⟩⟩
  obtain ⟨_,e⟩ := cold_written q
  exact ⟨_,.inr ⟨l,q,e⟩⟩

namespace Provider
variable (P : Provider n r h) (m : Method n)

def StepRun (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)) (i : Nat) :=
  o.kind = .ask ∧ i = 0 ∨ ∃ u : o.kind ≠ .ask,
    let b := P.serve m a p o q
    UpdateRun a.x b.active.x (P.move a.state p o u q).2 b.time i

theorem run_exists (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)) :
    ∃ i, P.StepRun m a p o q i := by
  rcases o with ⟨(_|_|_),x,y⟩
  · obtain ⟨_,z⟩ := updated (P.change m a p ⟨.insert,x,y⟩ (fun e => nomatch e) q).1
    exact ⟨_,.inr ⟨(fun e => nomatch e),z⟩⟩
  · obtain ⟨_,z⟩ := updated (P.change m a p ⟨.delete,x,y⟩ (fun e => nomatch e) q).1
    exact ⟨_,.inr ⟨(fun e => nomatch e),z⟩⟩
  · exact ⟨0,.inl ⟨rfl,rfl⟩⟩

theorem single {a : P.Active X} {p : planar X} {o : Op n} {q : planar (after X o)}
    (z : P.StepRun m a p o q i) :
    let b := P.serve m a p o q
    b.time+i ≤ multiplier n * b.time ∧ Model.answer X o b.bit ∧
      (o.kind = .ask → bound n 1 2 lookupCost 4 (b.time+i)) ∧
      bound n 1 1 (2*(price*4^3*6)) 3 (a.x.bytes+b.active.x.bytes) := by
  have s := P.serve_ok m a p o q
  refine ⟨?_,s.1,?_,a.x.peak _⟩
  · rcases z with ⟨_,rfl⟩|⟨_,⟨_,e⟩|⟨_,_,e⟩⟩
    · exact Nat.le_mul_of_pos_left _ (by unfold multiplier; omega)
    · exact e.bill
    · exact e.bill
  · intro ask
    rcases z with ⟨_,rfl⟩|⟨u,_⟩
    · exact s.2.1 ask
    exact (u ask).elim

inductive Metered : {X : Graph n} → P.Active X → Nat → Nat → Nat → Prop where
  | done {X : Graph n} (a : P.Active X) : Metered a 0 0 0
  | op {X : Graph n} {a : P.Active X} {j t s i} (p : planar X) (o : Op n)
      (q : planar (after X o)) :
      P.StepRun m a p o q i → Metered (P.serve m a p o q).active j t s →
      Metered a (j+1) (t+(P.serve m a p o q).time) (s+i)

theorem extend_stream {a : P.Active X} (z : P.Stream m a j t) :
    ∃ i, P.Metered m a j t i := by
  induction z with
  | done => exact ⟨_,.done _⟩
  | op p o q _ ih =>
    obtain ⟨_,v⟩ := ih
    obtain ⟨_,u⟩ := P.run_exists m _ p o q
    exact ⟨_,.op p o q u v⟩

theorem meter_bound {a : P.Active X} (z : P.Metered m a j t i) :
    P.Stream m a j t ∧ t+i ≤ multiplier n * t := by
  induction z with
  | done => exact ⟨.done _,Nat.zero_le _⟩
  | op p o q s _ ih =>
    have := (P.single m s).1
    refine ⟨.op p o q ih.1,?_⟩
    rw [Nat.mul_add]
    omega

def Signed :=
  (∀ {X : Graph n} (p : planar X),
    let a := P.start m p
    (∃ i, WrittenIndex a.1.x EmptyCache a.2 i ∧ bound n 1 1 (21025001*coldRate) 5 (a.2+i)) ∧
    (∀ j t, P.Stream m a.1 j t → ∃ i, P.Metered m a.1 j t i) ∧
    ∀ j t i, P.Metered m a.1 j t i →
      bound n 1 2 (21025001*(2*((h+j*(r+1))*operationRate))) 7 (t+i)) ∧
  ∀ {X : Graph n} (a : P.Active X) (p : planar X) (o : Op n) (q : planar (after X o)),
    let b := P.serve m a p o q
    (∃ i, P.StepRun m a p o q i) ∧ Model.answer X o b.bit ∧
      (∀ i, P.StepRun m a p o q i → o.kind = .ask → bound n 1 2 lookupCost 4 (b.time+i)) ∧
      bound n 1 1 (2*(price*4^3*6)) 3 (a.x.bytes+b.active.x.bytes)

theorem signed : P.Signed m := by
  constructor
  · intro X p
    obtain ⟨i,e⟩ := cold_written (m.load (P.view (P.first p)))
    obtain ⟨cold,live⟩ := (P.online m).1 p
    refine ⟨⟨i,e,scale_bill cold e.bill⟩,fun _ _ z => P.extend_stream m z,?_⟩
    intro j t k q
    obtain ⟨a,b⟩ := P.meter_bound m q
    exact scale_bill (live _ _ a) b
  intro X a p o q
  obtain ⟨i,z⟩ := P.run_exists m a p o q
  have u := P.single m z
  exact ⟨⟨_,z⟩,u.2.1,fun _ v => (P.single m v).2.2.1,u.2.2.2⟩

theorem signed_online (pos : 0 < n) :
    ∃ f : Method n, ∀ r h (Q : Provider n r h), Q.Signed f :=
  ⟨method pos,fun _ _ Q => Q.signed _⟩

end Provider
end Reach.Pairs
