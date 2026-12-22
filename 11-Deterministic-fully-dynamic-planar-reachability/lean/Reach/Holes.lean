module
public import Reach.Load

@[expose] public section

/-! A connected outside tree path does not pass through the cluster.
A face assignment constant along such paths uses only as many values
as there are incident tree edges. -/
namespace Reach.Boundary
variable {V E F : Type} {ends : E → V × V} {tree : E → Prop}
  {inside : V → Bool} {k : Nat}

def exterior (ends : E → V × V) (tree : E → Prop) (inside : V → Bool) :=
  fun x y => travel ends tree x y ∧ inside x = false ∧ inside y = false

def far (ends : E → V × V) (inside : V → Bool) (e : E) : V :=
  if inside (ends e).1 then (ends e).2 else (ends e).1

def near (ends : E → V × V) (inside : V → Bool) (e : E) : V :=
  if inside (ends e).1 then (ends e).1 else (ends e).2

theorem first_exit {x y : V} (hx : inside x = true) (hy : inside y = false)
    (path : Path (travel ends tree) x y) :
    ∃ e, tree e ∧ cut ends inside e ∧
      Path (exterior ends tree inside) (far ends inside e) y := by
  induction path with
  | nil => simp_all
  | @step a b _ arc ih =>
    cases ha : inside a with
    | false =>
      obtain ⟨e,te,ce,p⟩ := ih ha
      exact ⟨e,te,ce,p.step ⟨arc,ha,hy⟩⟩
    | true =>
      obtain ⟨e,t,eq⟩ := arc
      refine ⟨e,t,?_,?_⟩
      · rcases eq with eq|eq <;> simp [cut,eq,ha,hy]
      · rcases eq with eq|eq <;> simp [far,eq,ha,hy] <;> exact .nil

theorem split_ends {e : E} (ce : cut ends inside e) :
    inside (near ends inside e) = true ∧ inside (far ends inside e) = false := by
  unfold cut at ce
  cases a : inside (ends e).1 <;> cases b : inside (ends e).2 <;>
    simp_all [near,far]

theorem holes (edges tree : E → Prop) (ends : E → V × V)
    (inside : V → Bool) (face : E → F)
    (sub : ∀ e, tree e → edges e)
    (connect : ∀ e, edges e → cut ends inside e →
       Path (travel ends tree) (near ends inside e) (far ends inside e))
    (planar : ∀ e j, edges e → edges j → cut ends inside e → cut ends inside j →
       Path (exterior ends tree inside) (far ends inside e) (far ends inside j) →
       face e = face j)
    (adjacent : Budget (fun e => tree e ∧ cut ends inside e) k) :
    Budget (fun f => ∃ e, edges e ∧ cut ends inside e ∧ face e = f) k := by
  obtain ⟨L,l,member⟩ := adjacent
  refine ⟨L.map face,by rwa [List.length_map],?_⟩
  rintro f ⟨e,ee,c,rfl⟩
  obtain ⟨a,b⟩ := split_ends c
  obtain ⟨j,t,h,p⟩ := first_exit a b (connect e ee c)
  exact List.mem_map.mpr ⟨j,member _ ⟨t,h⟩,planar _ _ (sub _ t) ee h c p⟩

end Reach.Boundary
