module

public import RangeMode.AgGridSchedule

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
open Sweep (Pool)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {A : I → List Nat} {z : ∀ i, Geometry (a i)}
  {r : Bool} {x y l : I → Nat}

structure Directed (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (z : ∀ i, Geometry (a i)) (rev : Bool) : Prop extends SurveyGrid e a A z where
  store : Archive e a (fun i => (z i).initial (A i) rev)

theorem Directed.pull (h : Directed e a A z r) (hf : Refines e g f) :
    Directed g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) r :=
  ⟨h.toSurveyGrid.pull hf,h.store.pull hf⟩

theorem Directed.picks (h : Directed e a A z r) (hl : Know e l)
    (hi : ∀ i, l i<(a i).screen.delay) :
    Picks e a (fun i => ((z i).grid.z r).row ((a i).common.P (A i)) (l i)) (fun i => (a i).w) :=
  h.store.picks hl hi

theorem Geometry.phase_eq {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool)
    (x y : Nat) :
    chosenPhase a (z.initial A r) x y=z.grid.phase (a.common.P A) r x y := by
  let q := z.grid.z r
  let P := a.common.P A
  have he (l : Nat) : light a (phasePool a (z.initial A r) l) x y=q.short P l x y := by
    change decide (q.s*Deep.weight (q.row P l).d ((q.row P l).step q.s x y) ≤
      8*(q.row P l).d)=_
    rw [(q.same P l).2.1]; rfl
  exact congrArg (fun v => Directory.champion v a.screen.delay)
    (funext (fun l => congrArg bit (he l)))

theorem Directed.phase (h : Directed e a A z r)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Eval e (fun i => (z i).grid.phase ((a i).common.P (A i)) r (x i) (y i))
      (fun i => edgeWork (a i) 9) :=
  (h.store.phase hx hi hy hl).congr (fun _ => Geometry.phase_eq ..)

theorem Geometry.phase_lt {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool)
    (x y : Nat) : z.grid.phase (a.common.P A) r x y<a.screen.delay :=
  (Directory.champion_spec (phasePos a) _).1

structure Both (e : Env I) (a : I → Band.Params) (A : I → List Nat)
    (z : ∀ i, Geometry (a i)) : Prop extends SurveyGrid e a A z where
  forward : Archive e a (fun i => (z i).initial (A i) false)
  backward : Archive e a (fun i => (z i).initial (A i) true)

theorem Both.pull (h : Both e a A z) (hf : Refines e g f) :
    Both g (fun i => a (f i)) (fun i => A (f i)) (fun i => z (f i)) :=
  ⟨h.toSurveyGrid.pull hf,h.forward.pull hf,h.backward.pull hf⟩

theorem Both.side (h : Both e a A z) (r : Bool) : Directed e a A z r := by
  cases r
  · exact ⟨h.toSurveyGrid,h.forward⟩
  exact ⟨h.toSurveyGrid,h.backward⟩

theorem Both.lost (h : Both e a A z)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G) :
    Test e (fun i => (z i).grid.lost ((a i).common.P (A i)) (x i) (y i))
      (fun i => edgeWork (a i) 2) :=
  ((Survey.bad h.toRefs hx hi hy hl).or ((h.forward.step hx hi hy hl).atTime _)).or
    ((h.backward.step hy hl hx hi).atTime _)

end RangeMode.AG
