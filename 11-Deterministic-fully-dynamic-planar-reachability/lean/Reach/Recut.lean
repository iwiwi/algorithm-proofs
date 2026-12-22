module
public import Reach.Indexed

@[expose] public section

/-! Reading first returns backwards. Ring uniqueness is used
to install a specified origin for a cyclic boundary list. -/
namespace Reach.Tape
open Flux
variable {X Y : Type} {f : X → X} {g : Y → Y} {h : X → Y}
    {x y : X} {l k : List X} {P : PredV X}

theorem Line.send (p : Line f x y l) (t : P x) (next : ∀ a, P a → P (f a))
    (ok : ∀ a, P a → g (h a) = h (f a)) :
    Line g (h x) (h y) (l.map h) := by
  induction p with
  | stop => exact .stop _
  | go q ih =>
    rw [List.map_cons]
    apply Line.go
    rw [ok _ t]
    exact ih (next _ t)

theorem Line.invert (p : Line f x y l) (t : P x) (next : ∀ a, P a → P (f a))
    (ok : ∀ a, P a → g (h (f a)) = h a) :
    Line g (g (h y)) (g (h x)) (l.reverse.map h) := by
  induction p with
  | stop => exact .stop _
  | @go a b l p ih =>
    have q := ih (next _ t)
    rw [ok _ t] at q
    rw [List.reverse_cons,List.map_append]
    exact q.join (.go (.stop _))

theorem nonempty_head (r : Ring f x l) : ∃ t, l = x :: t := by
  cases e : l with
  | nil => have m := r.start; simp [e] at m
  | cons a l =>
    have t := r.line
    rw [e] at t
    exact ⟨_,by rw [(step_line t).1]⟩

theorem Ring.unique (r : Ring f x l) (z : Ring f x k) : l = k := by
  have leg (b : List X) (s : Ring f x b) : Leg f (fun a => a = x) x x b := by
    obtain ⟨u,rfl⟩ := nonempty_head s
    exact ⟨_,rfl,(step_line s.line).2,rfl,
      fun w m e => (List.nodup_cons.mp s.once).1 (e ▸ m)⟩
  exact ((leg _ r).unique (leg _ z)).2

theorem Ring.opposite {u : X → X} (r : Ring f x l) (ok : ∀ b, u (f b) = b) :
    Ring u (u x) l.reverse := by
  have b := r.line.invert (h := id) (P := fun _ => True) True.intro
    (fun _ _ => True.intro) (fun a _ => ok a)
  rw [List.map_id] at b
  refine ⟨b,b.start ?_,(List.reverse_perm _).nodup_iff.mpr r.once⟩
  obtain ⟨_,e⟩ := nonempty_head r
  simp [e]

def orderList (flip : Bool) (l : List X) := if flip then l.reverse else l

theorem ordered_mem {b : Bool} : x ∈ orderList b l ↔ x ∈ l := by cases b <;> simp [orderList]

theorem recut_ring {u : X → X} {b : Bool} (r : Ring f x l)
    (same : b = false → ∀ a, u a = f a)
    (opp : b = true → ∀ a, u (f a) = a) :
    ∃ a, Ring u a (orderList b l) := by
  cases b
  · have eq := funext (same rfl)
    subst u; exact ⟨_,r⟩
  · exact ⟨_,r.opposite (opp rfl)⟩

theorem Line.live (p : Line f x y l) (t : P x) (next : ∀ a, P a → P (f a)) :
    ∀ a, a ∈ l → P a := by
  intro a m
  have q := (p.around m).1
  clear m p
  induction q with
  | nil => exact t
  | step _ e ih => exact e ▸ next _ ih

end Reach.Tape
