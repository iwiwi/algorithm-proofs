module
public import Reach.CotreeDarts

@[expose] public section

/-! A tree on darts built by opening each face orbit and retaining the duals of cotree edges. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable (c : Drawing G)

def freeSide (c : Drawing G) (T : Rel V) :=
  fun x => ¬onTree c T x ∧ marked (pick (fun y => two y (c.s.t y))) x

theorem free_either (u : c.X) (h : ¬onTree c T u) :
    freeSide c T u ↔ ¬ freeSide c T (c.s.t u) := by
  let f := fun y => two y (c.s.t y)
  have a : pick f u = pick f (c.s.t u) := by
    apply pick_congr.mpr
    funext z
    simp [f,two,c.s.inv,or_comm]
  have b : u = pick f u ∨ u = c.s.t (pick f u) :=
    show f (pick f u) u from by rw [pick_eq f u]; exact .inl rfl
  have k := c.active u
  have t : ¬onTree c T (c.s.t u) := fun e => h ((onTree_pair c u).mp e)
  change (¬onTree c T u ∧ pick f u = u) ↔ ¬(¬onTree c T (c.s.t u) ∧ pick f (c.s.t u) = c.s.t u)
  rw [←a]
  rcases b with b|b
  · rw [b.symm]; grind
  have l : c.s.t u = pick f u := (congrArg c.s.t b).trans (c.s.inv _)
  rw [←l]; grind

theorem free_count :
    size (onTree c T) + 2 * size (freeSide c T) = pop c.X := by
  let P := freeSide c T
  have f (x) : ¬onTree c T x ↔ P x ∨ P (c.s.t x) := by
    constructor
    · intro h
      by_cases t : P (c.s.t x)
      · exact .inr t
      exact .inl ((free_either c x h).mpr t)
    rintro (a|b)
    · exact a.1
    exact fun t => b.1 ((onTree_pair c _).mpr t)
  have k : size (fun x => ¬ onTree c T x) = size P + size P := by
    rw [size_ext f,size_union (fun x a => (free_either c x a.1).mp a),mate_count]
  have l : pop c.X = size (onTree c T) + size (fun x => ¬ onTree c T x) := by
    rw [←size_union (fun _ h a => a h),←size_all]
    exact size_ext (fun x => (iff_true_intro (Classical.em _)).symm)
  change size (onTree c T) + 2 * size P = _
  omega

def uncut (c : Drawing G) := compl (marked (pick (Orbit c.s.face)))

abbrev Tie (c : Drawing G) (T : Rel V) := Subtype (uncut c) ⊕ Subtype (freeSide c T)

def lace (c : Drawing G) (T : Rel V) : Cable (Tie c T) c.X
  | .inl a => (a.val, c.s.face a.val)
  | .inr a => (a.val, c.s.t a.val)

theorem lace_count [Listed V] (s : Span G T r d) : pop (Tie c T) + 1 = pop c.X := by
  have k : size (uncut c) + cycles c.s.face = pop c.X := by
    unfold cycles
    rw [←mark_count,←size_union (fun _ a b => a b),←size_all]
    exact size_ext (fun _ => iff_true_intro (or_comm.mp (Classical.em _)))
  have q := free_count c (T:=T)
  have j := onTree_count c s
  have e := c.exact_euler
  rw [pop_sum,pop_sub,pop_sub]
  omega

end Reach.Paths
