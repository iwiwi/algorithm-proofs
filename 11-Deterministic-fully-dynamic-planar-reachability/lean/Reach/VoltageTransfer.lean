module
public import Reach.Stamps

@[expose] public section

/-! Relate words in the compressed tracing algorithm to actual words
of parent edge labels. Only the strip bits and the selected child
closing bits are consulted by the new suffix and prefix operations. -/
namespace Reach.Ribbons
open Flux Words Signs Contours

variable {I H X F B E V : Type} {g : Trace I H X F B} {r : Route g}
  {a : Bool → F} {q : F → List E} {k : Bool → List (List E)}
  {s : Signal (Sum B H)} {t : Signal E} {p : Ends V E}
  {d : Ends F E} {L : List E}

structure Splice (r : Route g) (E : Type) where
  link : B → E
  gap : X → List E
  padding : F → List E
  chunks : Bool → List (List X)

def block (r : Route g) (u : Splice r E) (x : X) : List E :=
  match r.via x with
  | none => u.gap x
  | some b => u.link b :: u.gap x

variable {u : Splice r E}

structure Expansion (u : Splice r E) (q : F → List E) (k : Bool → List (List E)) : Prop where
  faces : ∀ f, (q f).Perm ((r.cells f).flatMap (block r u) ++ u.padding f)
  stops : ∀ j, k j = (u.chunks j).map (List.flatMap (block r u))

variable [DecidableEq X]

structure Local (u : Splice r E) (s : Signal (Sum B H)) (t : Signal E) : Prop where
  longSide : ∀ b, t (u.link b) = s (.inl b)
  old : ∀ x, parity (u.gap x) t =
    if g.last (g.hole x) = x then s (.inr (g.hole x)) else false
  hidden : ∀ f, parity (u.padding f) t = false

def reduced (r : Route g) (s : Signal (Sum B H)) (chunks : Bool → List (List X)) :=
  fun j => (chunks j).map (fun w => parity (w.flatMap (stamp r)) s)

theorem local_step (h : Local u s t) (x : X) :
    parity (block r u x) t = parity (stamp r x) s := by
  rw [stamp,Words.append]
  have last : parity (close g x) s = parity (u.gap x) t := by
    rw [h.old,close]
    split <;> simp [parity]
  rw [last]
  unfold block crossing
  cases r.via x <;> simp [parity,h.longSide]

theorem read_steps (h : Local u s t) (w : List X) :
    parity (w.flatMap (block r u)) t = parity (w.flatMap (stamp r)) s := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,List.flatMap_cons,Words.append,Words.append,local_step h,ih]

theorem bits (e : Expansion u q k) (h : Local u s t) (j : Bool) :
    reduced r s u.chunks j = signals t (k j) := by
  rw [e.stops,signals,List.map_map]
  exact List.map_congr_left (fun w _ => (read_steps h w).symm)

variable [DecidableEq F] [DecidableEq I]

theorem recover (e : Expansion u q k) (h : Local u s t) (o : Solution g a s)
    (m : Tours p d L q) : Wired d L a k t (reduced r s u.chunks) := by
  refine ⟨?_,bits e h⟩
  classical
  funext f
  rw [← incidence_read m,perm (e.faces f),Words.append,h.hidden,Bool.xor_false,
    read_steps h,perm (incidence r f),local_parity,o.even]
  simp [plus,unit]

end Reach.Ribbons
