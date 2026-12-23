module
public import Two.Frontier.RatesMax

@[expose] public section
namespace Two
open Keys Duo Change

/-- At a spatial site, `raw` is the incoming product before the local adjustment. -/
structure Lamp where
  duo : Duo
  raw : Int → Int
  seen : Marks
  onSet : Keys
  cap : Signal

namespace Lamp

def q (P : Int) (x : Lamp) := mode P x.duo x.onSet
def mixed (P : Int) (x : Lamp) (z : Int) := max (x.raw z) (x.q P z)
def light (P : Int) (b : Bool) (x : Lamp) :=
  if b then effect P x.duo x.raw x.onSet x.cap else x.raw

def held (x : Lamp) := x.seen.fronts.union x.seen.high
def margin (x : Lamp) := x.seen.middle.union x.onSet
def credit (P : Int) (x : Lamp) := venue P x.raw (x.q P) x.held x.margin
def cut (P : Int) (x : Lamp) := pulse P (x.light P true) x.cap

structure Ok (P : Int) (x : Lamp) : Prop where
  jobs : x.duo.Ok P
  raw : Circle P x.raw
  flags : Tags P x.duo x.raw x.seen
  inside : x.seen.Valid P
  active : Inside P x.onSet

variable {P : Int} {x y : Lamp} {p : Signal} {b : Bool}

theorem pulse_ok (h : 0 < P) (f : Int → Int) (p : Signal) :
    Inside P (pulse P f p) := by
  cases p with
  | none => exact fun _ v => (not_mem _ v).elim
  | some z => exact Inside.one h _

theorem pulse_le (P : Int) (f : Int → Int) (p : Signal) :
    (pulse P f p).size ≤ 1 := by
  cases p <;> simp [pulse,Keys.size,Keys.one,Keys.empty]

theorem Ok.mode (v : Ok P x) : Circle P (x.q P) := v.jobs.mode _

theorem Ok.mixed (v : Ok P x) : Circle P (x.mixed P) := v.raw.max v.mode

theorem Ok.light (hp : 0 < P) (v : Ok P x) (b : Bool) :
    Circle P (x.light P b) := by
  cases b with
  | false => exact v.raw
  | true => exact (clamp_lift hp v.jobs.base _).circle.cat v.mixed

theorem Ok.above (hp : 0 < P) (v : Ok P x) (b : Bool) (z : Int) :
    x.duo.f z ≤ x.light P b z := by
  cases b with
  | false => exact v.flags.above _
  | true =>
    have t := v.flags.above (clamp P x.duo.f x.cap z)
    rw [clamp_keep hp v.jobs.base] at t
    exact Int.le_trans t (Int.le_max_left ..)

theorem Ok.lower (v : Ok P x) (z : Int) (h : x.q P z < x.raw z) :
    repeats P x.held (x.q P z) :=
  (mem_union ..).mpr (v.flags.over _ z h)

theorem Ok.upper (v : Ok P x) (z : Int) (h : x.raw z < x.q P z) :
    repeats P x.margin (x.raw z) :=
  (mem_union ..).mpr (v.flags.below _ z h)

theorem credit_bound (P : Int) (x : Lamp) : x.credit P ≤ x.seen.total+x.onSet.size := by
  have h := venue_le P x.raw (x.q P) x.held x.margin
  have := card_union x.seen.fronts x.seen.high
  have := card_union x.seen.middle x.onSet
  simp only [credit,held,margin,Marks.total] at *
  omega

theorem Ok.uncap (hp : 0 < P) (u : Ok P x) :
    Lifted P ⟨x.light P true,x.mixed P⟩ (x.cut P) := by
  have c := u.mixed
  have f (z : Int) : x.light P true z = x.mixed P (clamp P x.duo.f x.cap z) := rfl
  refine ⟨u.light hp true,c,pulse_ok hp (x.light P true) x.cap,fun z =>
    c.mono ((clamp_lift hp u.jobs.base _).down z),?_⟩
  intro z h
  change x.light P true z ≠ x.mixed P z at h
  unfold cut
  generalize e : x.cap = p
  rw [f,e] at h
  cases p with
  | none => exact False.elim (h rfl)
  | some p =>
    rcases gate_or P p (tip P x.duo.f p) z with r|r
    · exact False.elim (h (congrArg _ r))
    apply (mem_one ..).mpr
    have k : x.light P true z%P = x.light P true p%P := by
        rw [f,f,e]
        apply c.congr
        change gate P p (tip P x.duo.f p) z%P = gate P p (tip P x.duo.f p) p%P
        rw [gate_idle (x:=p) (by
          have t := turn_eq (clamp_low hp u.jobs.base p) (tip_above hp u.jobs.base p)
          omega)]
        exact r
    exact k

end Lamp
end Two
