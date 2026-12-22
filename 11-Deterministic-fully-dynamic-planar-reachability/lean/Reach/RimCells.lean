module
public import Reach.RimLift

@[expose] public section

/-! A model of the cyclic rim on the neighbors of a contracted
vertex. Each cell takes the origins of active residual darts in
one of the old faces, so adjacent cells need no shared vertex. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G : Rel V} {a b : V}

def cell (d : Drawing (contract G a b)) (x : d.X) (v : V) :=
  ∃ w, Orbit d.s.face x w ∧ internal d.s d.p a w ∧ d.p w = v

namespace Hub
variable (h : Hub G a b) (d : Drawing (contract G a b)) {x y w : d.X}
include h

theorem cell_away {v} (m : cell d x v) : rest G a b v := by
  obtain ⟨u,_,i,rfl⟩ := m
  exact h.aside (d.present _) i.1

theorem cell_start (l : d.p x = a) (n : d.s.r x ≠ x) : cell d x (d.p (d.s.t x)) :=
  ⟨_,orbit_edge _ _,h.forward d l n,d.face_label x⟩

theorem cell_sep (l : d.p x = a) (r : d.p y = a) {v}
    (i : cell d x v) (j : cell d y v) : x = y := by
  obtain ⟨u,f,m,rfl⟩ := i
  obtain ⟨w,g,n,e⟩ := j
  have t := h.through_gap d l f m.1
  have q := h.through_gap d r g n.1
  have z := h.unique_rest d m n e.symm
    (((orb_rev (hide d.s d.p a).face_inj t).trans (h.back_rim d l r)).trans q)
  subst w
  exact h.unique_hub d l r (f.trans (orb_rev d.s.face_inj g))

theorem cell_walk (l : d.p x = a) (p : Orbit d.s.face x w) (m : internal d.s d.p a w) :
    Within G (cell d x) (d.p (d.s.t x)) (d.p w) := by
  induction p with
  | nil => exact (m.1 l).elim
  | @step u v q e ih =>
    have t := (congrArg d.p e.symm).trans (d.face_label u)
    by_cases k : d.p u = a
    · obtain rfl := h.unique_hub d l k q
      rw [t]; exact .nil
    have z : internal d.s d.p a u := ⟨k,fun g => m.1 (t.trans g)⟩
    have j : cell d x (d.p v) := ⟨v,q.step e,m,rfl⟩
    exact (ih z).step ⟨⟨u,q,z,rfl⟩,j,t.symm ▸ remains d z⟩

theorem cell_connected (l : d.p x = a) (n : d.s.r x ≠ x) :
    connected G (cell d x) := by
  refine ⟨⟨_,h.cell_start d l n⟩,?_⟩
  rintro u v ⟨i,f,m,rfl⟩ ⟨j,g,t,rfl⟩
  exact ((h.sym.on _).rev (h.cell_walk d l f m)).trans (h.cell_walk d l g t)

theorem cell_touch (l : d.p x = a) (n : d.s.r x ≠ x) :
    Touch G (cell d x) (cell d (d.s.r x)) := by
  obtain ⟨u,f⟩ := onto_inj (f:=d.s.face) d.s.face_inj (d.s.t x)
  have t := (congrArg d.p f.symm).trans (d.face_label u)
  have k : Orbit d.s.face (d.s.r x) u :=
    orb_rev d.s.face_inj ((Path.edge (E:=Step d.s.face) f).step (d.face_mate x))
  have i : internal d.s d.p a u := by
    refine ⟨fun e => ?_,fun e => d.far l (t.trans e)⟩
    have z := h.unique_hub d (d.r_at l) e k
    exact n (z.trans (d.simple _ _ (e.trans l.symm) t.symm))
  exact ⟨d.p (d.s.t x),d.p u,h.cell_start d l n,
    ⟨u,k,i,rfl⟩,h.sym (t.symm ▸ remains d i)⟩

end Hub
end Reach.Wagner
