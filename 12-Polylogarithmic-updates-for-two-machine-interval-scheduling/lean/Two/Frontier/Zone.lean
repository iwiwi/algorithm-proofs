module
public import Two.Frontier.Region

@[expose] public section
namespace Two
open Duo

structure Zone where
  P : Int
  H : Nat
  h : Nat
  z : Int
  t : Tape
  p : Signal

namespace Zone

def jobs (c : Zone) := c.t.region c.P c.z c.h
def base (c : Zone) (b : Bool) := offset c.z (c.h-1) b
def subjobs (c : Zone) (b : Bool) := c.t.region c.P (c.base b) (c.h-1)
def tag (_c : Zone) := true
def depth (c : Zone) := c.h+1
def rank (c : Zone) := c.h
def level (c : Zone) := layer c.rank c.tag
def focus (c : Zone) := chooseSignal c.P (first c.P c.jobs) c.tag c.p
def lower (c : Zone) (b : Bool) :=
  normal c.P (if b then pass c.focus (first c.P (c.subjobs false)) else c.focus)

def kid (c : Zone) (b : Bool) : Zone :=
  ⟨c.P,c.H,c.h-1,c.base b,c.t,c.lower b⟩

structure Ok (c : Zone) : Prop where
  pos : 0<c.P
  large : Large c.H
  limit : c.h+2 ≤ c.H
  lo : 0 ≤ c.z
  hi : c.z+2^c.h ≤ 2^levels c.P
  valid : c.t.Within c.P
  mark : clean c.P c.p
  usable : admissible c.P (first c.P c.jobs) c.p

variable {c : Zone}

theorem height (v : 0<c.h) (b : Bool) : (c.kid b).h+1=c.h :=
  Nat.sub_add_cancel v

theorem kidRank (v : 0<c.h) (b : Bool) : (c.kid b).level=c.rank := by
  exact Nat.sub_add_cancel v

theorem split (v : 0<c.h) :
    c.jobs=(c.kid true).jobs++(c.kid false).jobs := by
  simp only [jobs,kid,base,offset,ite_true,Bool.false_eq_true,ite_false]
  rw [←Tape.split,Nat.sub_add_cancel v]

theorem whole (v : 0<c.h) : first c.P c.jobs =
    fun x => first c.P (c.kid true).jobs (first c.P (c.kid false).jobs x) := by
  rw [split v]; exact funext (first_cat _ _ _)

theorem Ok.legal (v : c.Ok) : Legal c.P c.jobs :=
  v.valid.region v.pos _ _

theorem Ok.legalAt (v : c.Ok) (b : Bool) : Legal c.P (c.kid b).jobs :=
  v.valid.region v.pos _ _

theorem Ok.child (v : c.Ok) (h : 0<c.h) (b : Bool) : (c.kid b).Ok := by
  have a : 0<(2:Int)^(c.h-1) := twoPos _
  have e : 2^c.h = (2:Int)^(c.h-1)*2 :=
    (congrArg (fun n => (2:Int)^n) (Nat.sub_add_cancel h).symm).trans (Int.pow_succ ..)
  have y := v.lo
  have z := v.hi
  refine ⟨v.pos,v.large,Nat.le_trans (Nat.add_le_add_right (Nat.sub_le ..) _) v.limit,
    ?_,?_,v.valid,clean_normal v.pos _,?_⟩
  · simp only [kid,base,offset]; split <;> omega
  · simp only [kid,base,offset]; split <;> omega
  have g := v.usable
  rw [whole h] at g
  have u := admissible_children v.pos (first_lift v.pos (v.legalAt false).valid).circle
    (first_lift v.pos (v.legalAt true).valid).circle g c.tag
  rw [←whole h] at u
  have norm {p : Signal} {f : Int → Int} (q : admissible c.P f p) :
      admissible c.P f (normal c.P p) := by
    intro s
    have := q s
    cases p <;> simp_all only [normal,Option.map_some,ne_eq,not_true_eq_false,
      reduceCtorEq,not_false_eq_true]
  cases b
  · exact norm u.1
  exact norm u.2

theorem Ok.leaf (_v : c.Ok) (q : c.h=0) : c.jobs.length ≤ 1 := by
  rw [jobs,q]
  exact Tape.single ..

end Zone
end Two
