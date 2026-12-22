module
public import Reach.TourPin

@[expose] public section

/-! Tree pairs do not interlace. Their descendant cuts separate exactly the darts with distinct initial vertices. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
namespace Pin
variable {k : Rank} (t : Tour A E r k) {i j d l : Pin A E r}
  {π : Pin A E r → Pin A E r} (h : Inject π) (q : Chords.Linear π (num k))

include t

theorem cut_orbit (h : Inject π) (q : Chords.Linear π (num k)) (p : i.active) :
    Orbit (Chords.cut (plainRig h) (splitRig t h) i) j d ↔
      (Chords.band (num k) i (mate t i) j ↔ Chords.band (num k) i (mate t i) d) := by
  change Orbit (Chords.twist π i (pull t i)) _ _ ↔ _
  rw [on t p]
  exact Chords.cut_iff h q (Ne.symm (diff t i))

theorem moves (c : child A i.fromV i.along)
    (p : j.active) (s : ¬anc A i.along j.fromV) (v : anc A i.along j.along) : j=i :=
  let z := t.g.enters c p s v
  unique z.1 z.2

theorem parallel (c : child A i.fromV i.along) (p : j.active)
    (a : j≠i) (b : j≠mate t i) :
    Chords.band (num k) i (mate t i) j ↔ Chords.band (num k) i (mate t i) (mate t j) := by
  rw [cut_down t c,cut_down t c]
  constructor
  · intro m
    apply Classical.byContradiction
    intro n
    have e := moves t (j:=mate t j) c ((forest_both A) p) n m
    exact b (congrArg (mate t) e)
  intro m
  exact Classical.byContradiction (fun n => a (moves t c p n m))

theorem compatible (h : Inject π) (q : Chords.Linear π (num k)) :
    Chords.Compatible (plainRig h) (splitRig t h) := by
  refine ⟨fun _ => q.one _ _,?_⟩
  intro i j a b n m
  have r := (active_iff t).mp a.2
  have s := (active_iff t).mp b.2
  change j ≠ pull t i at m
  rw [on t r] at m
  rw [cut_orbit t h q r]
  change _ ↔ Chords.band (num k) i (mate t i) (pull t j)
  rw [on t s]
  rcases r with c|c
  · exact parallel t c s n m
  have u := parallel t (i:=mate t i) c s m n
  rw [inv,Chords.band_swap,Chords.band_swap (x:=mate t j)] at u
  exact u

theorem side_eq (p : i.active) (w : j.fromV = d.fromV) :
    Chords.band (num k) i (mate t i) j ↔ Chords.band (num k) i (mate t i) d := by
  rcases p with c|c
  · rw [cut_down t c,cut_down t c,w]
  have u : child A (mate t i).fromV (mate t i).along := c
  rw [Chords.band_swap,Chords.band_swap (x:=d)]
  have z := cut_down t u j
  have v := cut_down t u d
  rw [inv] at z v
  rw [z,v,w]

theorem keep (h : Inject π) (q : Chords.Linear π (num k))
    (u : Orbit (splitRig t h).face j d) (m : anc A r x) (b : anc A x j.fromV) :
    anc A x d.fromV := by
  by_cases n : r=x
  · subst x; exact d.property.1
  obtain ⟨v,c⟩ := t.g.climb m n
  let i : Pin A E r := ⟨(par A x,x),t.g.wood_sub ⟨v,m,.inl c⟩⟩
  have p : i.active := .inl c
  have w : Chords.Fresh (plainRig h) (splitRig t h) i := ⟨rfl,(active_iff t).mpr p⟩
  have y := (cut_orbit t h q p).mp ((extends_r t h).refines (compatible t h q) w u)
  rw [cut_down t (i:=i) c,cut_down t (i:=i) c] at y
  exact y.mp b

theorem vertex (h : Inject π) (q : Chords.Linear π (num k)) :
    Orbit (splitRig t h).face j d ↔ j.fromV = d.fromV := by
  constructor
  · intro e
    exact t.g.antisymm (keep t h q e j.property.1 (t.g.refl j.property.1.last))
      (keep t h q (orb_rev (splitRig t h).face_inj e) d.property.1 (t.g.refl d.property.1.last))
  intro w
  apply Chords.cohere (extends_r t h) (compatible t h q)
  refine ⟨q.one j d,?_⟩
  intro i p
  have v := (active_iff t).mp p.2
  exact (cut_orbit t h q v).mpr (side_eq t v w)

end Pin

end Reach.DF
