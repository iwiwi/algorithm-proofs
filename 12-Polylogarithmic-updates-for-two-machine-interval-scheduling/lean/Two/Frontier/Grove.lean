module
public import Two.Frontier.TapeEdit

@[expose] public section
namespace Two
open Machine Cell Calendar Keys

structure Dimensions where
  P : Int
  H : Nat

namespace Dimensions

def Ok (s : Dimensions) := 0<s.P ∧ Large s.H ∧ levels s.P+2≤s.H
def room (s : Dimensions) (n : Nat) := 3*bits n+1≤s.H
theorem room.lo {s : Dimensions} {n : Nat} (h : s.room n) : bits n+1 ≤ s.H := by
  unfold room at h; omega
def workload (s : Dimensions) := levels s.P+1+s.H+s.H
def zone (s : Dimensions) (t : Tape) : Zone :=
  ⟨s.P,s.H,levels s.P,0,t,some 0⟩
def mov (s : Dimensions) (t : Tape) (e : Edit) : Motion :=
  ⟨s.zone t,t.change e,some 0,e.key,false⟩

variable {s : Dimensions} {t : Tape} {e : Edit}

theorem Ok.zone (v : s.Ok) (q : t.Within s.P) : (s.zone t).Ok :=
  ⟨v.1,v.2.1,v.2.2,Int.le_refl _,
    by change (0:Int)+2^levels s.P≤_; rw [Int.zero_add]; exact Int.le_refl _,q,
    ⟨Int.le_refl _,v.1⟩,by intro _ n; cases n⟩

theorem Ok.mov (v : s.Ok) (q : t.Within s.P) (u : e.Within s.P) :
    (s.mov t e).Ok :=
  ⟨v.zone q,v.zone (q.change u),t.change_edits e,fun _ _ => rfl⟩

theorem mass (s : Dimensions) (t : Tape) (u : e.Within s.P) :
    (s.mov t e).mass=s.workload := by
  have q : (s.mov t e).hit :=
    ⟨Int.le_of_lt u.1,by
      change e.key<0+2^levels s.P
      rw [Int.zero_add]
      exact Int.lt_trans u.2.1 (levels_range _)⟩
  have h : (s.mov t e).old.h ≠ 0 := by change levels s.P ≠ 0; unfold levels bits; omega
  rw [Motion.mass,ite_eq_left q,ite_eq_right h]; rfl

end Dimensions

/-- The integer data structure. A batch of edits can repeat or overwrite
a position. This is useful when translating relabelings. -/
structure Grove where
  tape : Tape
  frames : Orchard
  time : List Nat

namespace Grove

def age (g : Grove) := Calendar.size g.time
def agenda (g : Grove) := schedule g.time
def zone (s : Dimensions) (g : Grove) := s.zone g.tape
def base (g : Grove) := g.frames.head.width 1
def prepare (s : Dimensions) (t : Tape) : Grove :=
  ⟨t,Orchard.plant (s.zone t),[]⟩
def walk (s : Dimensions) (g : Grove) (e : Edit) : Walk :=
  ⟨s.mov g.tape e,g.agenda,schedule (tick g.time),retain g.time⟩
def edit (s : Dimensions) (g : Grove) (e : Edit) : Grove :=
  ⟨g.tape.change e,(g.walk s e).next g.frames,tick g.time⟩

def bytes (s : Dimensions) (g : Grove) :=
  pair g.tape.bytes
    (pair (counter g.time) (g.frames.bytes (g.zone s) g.agenda))

def credits (s : Dimensions) (g : Grove) :=
  g.frames.score (g.zone s) g.agenda
def cost (s : Dimensions) (g : Grove) := g.age+6*(g.credits s/s.H^2)
def due (s : Dimensions) (g : Grove) (e : Edit) := (g.edit s e).cost s-g.cost s

structure Good (s : Dimensions) (g : Grove) : Prop where
  ok : s.Ok
  tape : g.tape.Within s.P
  order : g.time.Pairwise (· < ·)
  clock : s.room g.age
  clean : g.frames.Good (g.zone s) g.agenda
  sum : g.agenda.after g.frames.head.width 1=g.age*s.workload

variable {s : Dimensions} {g : Grove} {e : Edit} {t : Tape}

theorem Good.ready (v : g.Good s) (u : e.Within s.P) (y : s.room (g.age+1)) :
    (g.walk s e).Valid g.frames :=
  ⟨v.ok.mov v.tape u,Calendar.step v.order y,v.clean⟩

theorem size (s : Dimensions) (t : Tape) (q : t.Within s.P) :
    (prepare s t).base=t.size := by
  rw [base,prepare]
  simp only [Orchard.width_start]
  change (t.region s.P 0 (levels s.P)).length=t.size
  rw [q.whole,Tape.jobs_length]

theorem start (v : s.Ok) (q : t.Within s.P) : (prepare s t).Good s := by
  refine ⟨v,q,List.Pairwise.nil,?_,Orchard.complete (v.zone q),?_⟩
  · exact Nat.le_trans (by decide : 3*bits (0:Nat)+1≤100000000) v.2.1
  · exact (portion_self ..).trans (Nat.zero_mul _).symm

@[simp] theorem nextAge (s : Dimensions) (g : Grove) (e : Edit) :
    (g.edit s e).age=g.age+1 := Calendar.age _

theorem Good.next (v : g.Good s) (u : e.Within s.P) (y : s.room (g.age+1)) :
    (g.edit s e).Good s ∧ (g.edit s e).base=g.base := by
  have w := v.ready u y
  have a := w.tick.accumulate g.frames.head.width (s.mov g.tape e).mass
  have b : (g.edit s e).base=g.base := by
    change ((g.walk s e).next g.frames).head.width 1=g.base
    rw [w.renew]; exact a.1
  refine ⟨⟨v.ok,v.tape.change u,Calendar.ready v.order,by rw [nextAge]; exact y,
    w.finish.good,?_⟩,b⟩
  · rw [nextAge,Nat.succ_mul,←v.sum,←Dimensions.mass s g.tape u]
    change (g.walk s e).e.after ((g.walk s e).next g.frames).head.width 1=_
    rw [w.renew]; exact a.2

theorem Good.pay (v : g.Good s) (u : e.Within s.P) (y : s.room (g.age+1)) :
    let f := (g.walk s e).cost g.frames
    f ≤ g.due s e := by
  have w := v.ready u y
  have l : g.credits s+((g.walk s e).run g.frames).fee ≤ (g.edit s e).credits s := w.finish.money
  have j : (g.walk s e).paid g.frames = (g.edit s e).credits s-g.credits s := rfl
  have t : g.credits s+(g.walk s e).paid g.frames ≤ (g.edit s e).credits s := by omega
  have r := Nat.le_trans (Walk.sumFloor _ _ (H:=s.H^2) (Nat.pow_pos v.ok.2.1.pos)) (Nat.div_le_div_right t)
  have m := Nat.sub_le (1+6*((g.walk s e).paid g.frames/s.H^2)) (((g.walk s e).run g.frames).fee/s.H^2)
  have a : (g.walk s e).src.H=s.H := rfl
  simp only [Walk.cost,a,due,cost,nextAge]
  omega

end Grove
end Two
