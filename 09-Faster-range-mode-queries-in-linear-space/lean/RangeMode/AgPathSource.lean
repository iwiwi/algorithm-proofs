module

public import RangeMode.AgTrack

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : I → Path} {j k u : I → Nat}

theorem Track.endpoint (h : Track e a z) (p : Dataset e a A) (hu : Know e u) :
    Know e (fun i => blockEnd (z i) (A i).length (u i)) := by
  apply Know.casesLE hu p.n
  · have pp := p.pull (e.on_refines (Subtype.val (p:=fun i => u i≤(A i).length)))
    have hs := (hu.cut _).add (h.B.cut _) (pp.broad (fun i => by
      have := i.property; have := link_small (p.link i.val); have := h.BN i.val; omega))
    apply ((h.q.cut _).min ((hs.sub pp.room.one).div (h.B.cut _))).congr
    intro i; rw [blockEnd,ite_eq_left i.property]
  apply (h.q.cut _).congr
  intro i; rw [blockEnd,ite_eq_right (Nat.not_le_of_lt i.property)]

theorem Track.coord (h : Track e a z) (p : Dataset e a A)
    (hk : ∀ i, k i<(z i).F)
    (ht : Cached e (fun i => (A i).length)
      (fun i l => (soon (A i) (k i+1) (a i).L l : Int)))
    (hj : Know e j) (hi : ∀ i, j i<(z i).q) :
    Know e (fun i => (z i).path (A i) (k i) (j i)) := by
  have hx := hj.mul h.B (p.nat (fun i => Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.le_of_lt (hi i))) (Nat.le_of_eq (h.cover i))))
  apply Know.casesLE p.n hx
  · apply (h.q.cut _).congr
    exact fun i => (path_beyond i.property _).symm
  have hf := e.on_refines (Subtype.val (p:=fun i => j i*(z i).B<(A i).length))
  apply ((h.pull hf).endpoint (p.pull hf) ((ht.pull hf).at (hx.cut _) (fun i => i.property))).congr
  intro i
  exact (path_soon (h.bp i.val) (hk i.val) (Nat.le_of_lt (link_small (p.link i.val)))
    i.property).symm

theorem Track.source (h : Track e a z) (p : Dataset e a A)
    (hk : ∀ i, k i<(z i).F)
    (ht : Cached e (fun i => (A i).length)
      (fun i l => (soon (A i) (k i+1) (a i).L l : Int))) :
    Instant e (fun i => (z i).path (A i) (k i)) := by
  constructor
  intro J g b x hb hx
  apply Know.casesLE (h.q.pull hb) hx
  · apply ((h.q.pull hb).cut _).congr
    intro i
    apply (path_beyond _ _).symm
    exact Nat.le_trans (Nat.le_of_lt (link_small (p.link (b i.val)))) (Nat.le_trans
      (Nat.le_of_eq (h.cover _).symm) (Nat.mul_le_mul_right _ i.property))
  have hf := hb.trans (g.on_refines (Subtype.val (p:=fun i => x i<(z (b i)).q)))
  exact (h.pull hf).coord (p.pull hf) (fun _ => hk _) (ht.pull hf) (hx.cut _) (fun i => i.property)

end RangeMode.AG
