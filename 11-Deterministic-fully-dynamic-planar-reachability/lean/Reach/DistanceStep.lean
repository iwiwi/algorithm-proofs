module
public import Reach.DistancePrice

@[expose] public section

/-! Uniform transition program. Extending the deferred worklist is charged only for a newly marked vertex. -/
namespace Reach.Distance
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {E : Wave.Arcs} {T : Tree Nat} {R L M : List Nat} {i j x y z d B : Nat}

variable {G : I → Wave.Arcs} {Q : I → State}

theorem fast_loop (v : Quick Γ Q) : Quick Γ (fun i => loop (Q i)) :=
  (v.second.second.first.isEmpty.both v.second.second.second.isEmpty).neg

theorem fast_step (g : Quick Γ (fun i => group (G i))) (q : Quick Γ Q) :
    Makes Γ (fun i => step (G i) (Q i)) (fun i => cost (G i) (Q i)) := by
  apply q.second.second.first.listCases
  · intro J Δ π p e
    have a := p.get q
    exact ((a.first.pair (a.second.first.succ.pair (a.second.second.second.pair (empty Δ)))).congr
      (by intro j; simp [step,e])).cost _
  intro J Δ π x r p e v w
  have s := p.get q
  have t := s.first
  have u := s.second.first
  have m := s.second.second.second
  apply (t.get v).isSome.test
  · exact ((t.pair (u.pair (w.pair m))).on _ |>.congr
      (by intro j; simp [step,e,visit,j.property])).cost _
  let P := fun j => ((Q (π j)).1.get (x j)).isSome = false
  have b := ((p.get g).bucket v).append m
  have z := (t.save (v.pair u)).cost (fun j => ((group (G (π j))).bucket (x j)).length)
  apply ((z.pair ((u.cost _).pair ((w.cost _).pair b))).on P).congr
    (g:=fun j => step (G (π j.val)) (Q (π j.val))) (by
      intro j
      have h : ((Q (π j.val)).1.get (x j.val)).isSome = false := j.property
      simp [step,e,visit,h]) |>.relax
  intro j
  have h : ((Q (π j.val)).1.get (x j.val)).isSome = false := j.property
  simp [cost,e,h]

end Reach.Distance
