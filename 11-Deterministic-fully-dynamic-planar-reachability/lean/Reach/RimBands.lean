module
public import Reach.Forbidden

@[expose] public section

/-! Contract consecutive nonempty runs of the cyclic rim. -/
namespace Reach.Wagner
open Flux Tape
variable {V X : Type} {G : Rel V} {a b : V}

def band (d : Drawing (contract G a b)) (l : List d.X) (v : V) :=
  ∃ x, x ∈ l ∧ cell d x v

def spokes (d : Drawing (contract G a b)) (l : List d.X) :=
  ∀ x, x ∈ l → d.p x = a

def multiple (d : Drawing (contract G a b)) :=
  ∀ x, d.p x = a → d.s.r x ≠ x

def wants (d : Drawing (contract G a b)) (v : V) (x : d.X) :=
  G v (d.p (d.s.t x))

def separate (l k : List X) := ∀ x, x ∈ l → x ∈ k → False

theorem split_lists {i j k : List X} (n : (i++j++k).Nodup) :
    separate i j ∧ separate i k ∧ separate j k := by
  obtain ⟨w,_,u⟩ := List.nodup_append.mp n
  have d := (List.nodup_append.mp w).2.2
  exact ⟨fun _ a b => d _ a _ b rfl,fun _ a b => u _ (List.mem_append_left _ a) _ b rfl,
    fun _ a b => u _ (List.mem_append_right _ a) _ b rfl⟩

theorem split_four {i j k l : List X} (n : (i++j++k++l).Nodup) :
    separate i j ∧ separate i k ∧ separate i l ∧ separate j k ∧ separate j l ∧
    separate k l := by
  obtain ⟨w,_,u⟩ := List.nodup_append.mp n
  obtain ⟨p,q,r⟩ := split_lists w
  have t : separate (i++j++k) l := fun _ a b => u _ a _ b rfl
  exact ⟨p,q,fun _ a => t _ (List.mem_append_left _ (List.mem_append_left _ a)),
    r,fun _ a => t _ (List.mem_append_left _ (List.mem_append_right _ a)),
    fun _ a => t _ (List.mem_append_right _ a)⟩

theorem line_until {f : X → X} {x y z : X} {l k}
    (w : Line f x z (l ++ y::k)) : Line f x y l ∧ Line f y z (y::k) := by
  obtain ⟨_,p,q⟩ := w.breakAt
  have t := q
  cases q
  exact ⟨p,t⟩

theorem band_add {d : Drawing (contract G a b)} {x : d.X} {l} :
    band d (x::l) = fun v => cell d x v ∨ band d l v := by
  funext v
  simp only [band,List.mem_cons]
  apply propext
  constructor
  · rintro ⟨y,t|t,h⟩
    · subst y; exact .inl h
    exact .inr ⟨y,t,h⟩
  rintro (h|⟨y,t,h⟩)
  · exact ⟨x,.inl rfl,h⟩
  exact ⟨y,.inr t,h⟩

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b)) {x y z : d.X}
variable {l k : List d.X}

theorem line_spokes (u : d.p x = a) (w : Line d.s.r x y l) : spokes d l :=
  fun _ t => ((d.spot _ _).mp (w.around t).1).symm.trans u

theorem line_end (u : d.p x = a) (w : Line d.s.r x y l) : d.p y = a :=
  ((d.spot _ _).mp w.endPath).symm.trans u

include h

theorem band_apart (u : spokes d l) (v : spokes d k) (t : separate l k) :
    Apart (band d l) (band d k) := by
  rintro i ⟨x,m,w⟩ ⟨y,n,q⟩
  exact t x m ((h.cell_sep d (u _ m) (v _ n) w q).symm ▸ n)

theorem band_conn (g : multiple d) (u : d.p x = a) (w : Line d.s.r x y (x::l)) :
    connected G (band d (x::l)) := by
  induction l generalizing x with
  | nil =>
    have e : band d [x] = cell d x := by funext v; simp [band]
    rw [e]
    exact h.cell_connected d u (g _ u)
  | cons z l ih =>
    cases w with
    | go t =>
      have t' := t
      cases t
      obtain ⟨v,w⟩ := h.cell_connected d u (g _ u)
      obtain ⟨_,r⟩ := ih (d.r_at u) t'
      rw [band_add]
      refine ⟨v.imp (fun _ p => .inl p),join_region h.sym w r ?_⟩
      obtain ⟨i,j,p,q,e⟩ := h.cell_touch d u (g _ u)
      exact ⟨i,j,p,⟨_,.head _,q⟩,e⟩

theorem band_piece (g : multiple d) (u : d.p x = a) (w : Line d.s.r x y (x::l)) :
    Piece G a b (band d (x::l)) := by
  refine ⟨h.band_conn d g u w,?_⟩
  rintro v ⟨_,_,m⟩
  exact (h.cell_away d m).2

theorem band_contact (g : multiple d) (u : d.p x = a)
    (w : Line d.s.r x y (x::l)) (k : List d.X) :
    Touch G (band d (x::l)) (band d (y::k)) := by
  have last : ∃ z, z ∈ x::l ∧ d.s.r z = y := by
    have m : y ∈ x::(x::l).map d.s.r := by rw [w.index]; simp
    by_cases n : x = y
    · subst y
      cases w with
      | go t =>
        obtain ⟨v,i,e⟩ := line_tail t (g _ u)
        exact ⟨v,.tail _ i,e⟩
    exact List.mem_map.mp ((List.mem_cons.mp m).resolve_left (Ne.symm n))
  obtain ⟨z,m,rfl⟩ := last
  have t := line_spokes d u w z m
  obtain ⟨i,j,p,q,e⟩ := h.cell_touch d t (g _ t)
  exact ⟨i,j,⟨z,m,p⟩,⟨_,.head _,q⟩,e⟩

theorem band_spoke (g : multiple d) (u : d.p x = a) {v}
    (t : wants d v x) (l : List d.X) : Touch G (one v) (band d (x::l)) :=
  ⟨v,_,rfl,⟨x,.head _,h.cell_start d u (g _ u)⟩,t⟩

end Hub
end Reach.Wagner
