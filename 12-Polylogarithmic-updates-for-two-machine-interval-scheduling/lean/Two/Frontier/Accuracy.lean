module
public import Two.Frontier.Mass

@[expose] public section
namespace Two
open Duo

def Accurate (c : Zone) (x : Face) :=
  x.duo = ofJobs c.P c.jobs ∧ x.val = intended c.P c.jobs c.p

def Combine (c : Zone) (l r : Face) :=
  (l.product r).duo = ofJobs c.P c.jobs ∧
  (Site.born c.P c.tag l r c.p).light c.P c.tag = intended c.P c.jobs c.p

variable {c : Zone} {x l r : Face}

theorem Combine.correct (v : Combine c l r) (w : c.Ok) :
    Site.Correct c.P c.tag l r c.p :=
  Site.correct w.pos w.legal.valid v.1 v.2

theorem Accurate.unit (u : c.Ok) (h : c.jobs=[]) : Accurate c Face.unit := by
  rw [Accurate,h,ofJobs,show capped c.P []=id from funext (capped_empty u.pos)]
  refine ⟨rfl,?_⟩
  cases c.p <;> rfl

theorem Accurate.join (v : c.Ok) (h : 0<c.h) (a : Accurate (c.kid false) l)
    (b : Accurate (c.kid true) r) : Combine c l r := by
  have e : (l.product r).duo = ofJobs c.P c.jobs := by
    change l.duo.cat r.duo=_
    rw [a.1,b.1,Zone.split h]
    exact (jobs_cat v.pos ((Zone.split h) ▸ v.legal.valid)).symm
  have z := (v.legalAt false).valid
  have y := (v.legalAt true).valid
  have f : l.val=intended c.P (c.kid false).jobs c.focus :=
    a.2.trans (norm_signal v.pos z _)
  have g : r.val=intended c.P (c.kid true).jobs
      (pass c.focus (first c.P (c.kid false).jobs)) :=
    b.2.trans (norm_signal v.pos y _)
  refine ⟨e,Site.born_effect v.pos v.legal.valid v.usable e ?_⟩
  change (fun x => r.val (l.val x)) = intended c.P c.jobs c.focus
  rw [f,g]
  generalize c.focus=p
  rw [Zone.split h]
  cases p with
  | none => exact funext fun x => (first_cat ..).symm
  | some p => exact funext fun x => (second_cat ..).symm

theorem Zone.bottom (h : c.h=0) : c.tag=true ∧ c.depth=1 ∧ c.rank=0 := by
  simp [Zone.tag,Zone.depth,Zone.rank,h]

theorem Combine.leaf {t : Token} {d : Agenda} (v : c.Ok) (h : c.h=0)
    (a : t.Live c.P c.H d c.jobs) :
    Combine c ((t.tape c.P d).last d) Face.unit := by
  let x := (t.tape c.P d).last d
  have z := v.legal.valid
  have s := Token.one v.pos z (v.leaf h)
  have m : x.duo=ofJobs c.P c.jobs := by
    simp only [x,Ribbon.last,Token.tape,Token.record,Face.duo,ofJobs,a.latest,s]
  have y : x.val=first c.P c.jobs := by
    simp only [x,Ribbon.last,Token.tape,Token.record,Face.val,a.latest]
  have l : Face.unit.duo=ofJobs c.P [] := by
    rw [ofJobs,show capped c.P []=id from funext (capped_empty v.pos)]
    rfl
  have e : (x.product Face.unit).duo=ofJobs c.P c.jobs := by
    change x.duo.cat Face.unit.duo=_
    rw [m,l]
    exact (jobs_cat (t:=[]) (s:=c.jobs) v.pos z).symm
  refine ⟨e,?_⟩
  rw [(Zone.bottom h).1]
  exact Site.born_leaf v.pos z (v.leaf h) e y

end Two
