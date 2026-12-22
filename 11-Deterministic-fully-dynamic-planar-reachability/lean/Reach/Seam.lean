module
public import Reach.VoltageTransfer

@[expose] public section

/-! Publication of the next generation of gap bits. Swapping signs
by a prefix table puts all the odd parity on the final gap. Reflection
of a list reverses each walk but leaves that same gap distinguished. -/
namespace Reach.Words
open Flux Signs Contours
variable {V E F : Type} {p : Ends V E} {x y : V} {k : List (List E)} {l : List V}
  {s t : Signal E} {i : Bool} {f : Signal V}

def Seam (k : List (List E)) (s : Signal E) :=
  ∃ a w, k = a ++ [w] ∧ flat a s ∧ parity w s = true

theorem seam_path (g : Gaps p x y k l) (h : fixes s f k l i)
    (odd : parity k.flatten (plus s (delta p f)) = true) :
    Seam k (plus s (delta p f)) := by
  induction g generalizing i with
  | nil => contradiction
  | @step x y z a k l w e ih =>
    have t := later h
    rw [List.flatten_cons,Words.append] at odd
    by_cases empty : l = []
    · have kn : k = [] := by cases e <;> simp_all
      subst k
      refine ⟨[],a,rfl,by simp [flat],?_⟩
      simpa only [List.flatten_nil,parity,Bool.xor_false] using odd
    have hit : parity a (plus s (delta p f)) = false := by
      rw [linear,gradient w,start h,head_start e t empty]
      simp
    rw [hit,Bool.false_xor] at odd
    obtain ⟨b,v,rfl,u,eq⟩ := ih t odd
    refine ⟨a::b,v,rfl,?_,eq⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact hit
    · exact u _ m

def backwards (k : List (List E)) :=
  match k.reverse with
  | [] => []
  | w::a => a.map List.reverse ++ [w.reverse]

theorem backwards_seam (h : Seam k s) : Seam (backwards k) s := by
  obtain ⟨a,w,rfl,t,z⟩ := h
  refine ⟨a.reverse.map List.reverse,w.reverse,?_,?_,?_⟩
  · simp [backwards]
  · intro v m
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp m
    exact (perm (List.reverse_perm _) s).trans (t _ (List.mem_reverse.mp bm))
  · exact (perm (List.reverse_perm _) s).trans z

variable [DecidableEq F] {d : Ends F E} {L : List E} {c : Frame V} {T : PredV V}
    {q : F → List E} {a : Bool → F} {W : List F} {b : Bool → V}
    {K : Bool → List (List E)} {v : Bool → List Bool} {G : Net V}

structure Fresh (p : Ends V E) (L : List E) (q : F → List E) (W : List F)
    (K : Bool → List (List E)) (t : Signal E) (G : Net V) : Prop where
  respects : Respects G L p t
  faces : flat (W.map q) t
  marked : ∀ j, Seam (K j) t

variable [DecidableEq V]

theorem refresh (pl : Plane p d L) (z : Chart c T p d L a W q b K)
    (h : Wired d L a K s v) (arcs : Respects G L p s) :
    Fresh p L q W K (plus s (delta p (switches c v))) (gauge (switches c v) G) := by
  have charge : balance d L (plus s (delta p (switches c v))) =
      plus (unit (a false)) (unit (a true)) := by
    rw [Flux.sum,pl.rotation.switch,right_zero,h.1]
  have t := charge_words z.filled (z.faces true).unique charge
  refine ⟨renamed_arc arcs _,t.2.2,?_⟩
  intro j
  apply seam_path (z.path j) (valid_switch z.fit j (h.2 j))
  rw [z.edges]
  cases j
  · exact t.1
  · exact t.2.1

end Reach.Words
