module

public import RangeMode.AgCurveWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Contour Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {z : I → Path}
  {A : I → List Nat} {k j : I → Nat}

def fragments (z : Path) := z.q/z.t

theorem pieces_eq (z : Path) : fragments z*z.t=z.q :=
  Nat.div_mul_cancel z.tabs

theorem pieces_pos {z : Path} (h : 0<z.q) : 0<fragments z := by
  have := pieces_eq z
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,Nat.zero_mul] at this; omega

theorem Track.curve (h : Track e a z) (p : Scalars e a)
    (hu : Instant e (fun i => (z i).path (A i) (k i))) :
    Curve e a (fun i => fragments (z i)) (fun i => (z i).path (A i) (k i)) := by
  have he i : fragments (z i)*(a i).t=(z i).q := by rw [← h.span i,pieces_eq]
  have ht := p.t.congr (fun i => (h.span i).symm)
  refine ⟨p,h.q.div ht,fun i => pieces_pos (h.qp i),?_,?_,hu⟩
  · intro i; rw [he]; exact h.qN _
  intro i; rw [he]; exact (z i).path_ok _ _

def oneCurve (a : Band.Params) (z : Path) := roundTime a + curveTime a (fragments z)

theorem Track.row (h : Track e a z) (p : Dataset e a A)
    (hk : Know e k) (hi : ∀ i, k i<(z i).F) :
    Writes e (fun i => rowWords (fragments (z i)))
      (fun i => rowMem (fragments (z i)) (z i).t ((z i).path (A i) (k i)))
      (fun i => oneCurve (a i) (z i)) (fun i => 32*(a i).W) := by
  rw [show (fun i => rowMem (fragments (z i)) (z i).t ((z i).path (A i) (k i)))=
    (fun i => rowMem (fragments (z i)) (a i).t ((z i).path (A i) (k i))) by
      funext i; rw [h.span i]]
  have hp i := Nat.le_trans (hi i) (h.small i)
  have hx := p.soon (hk.add p.room.one (p.nat hp)) (fun i => Nat.succ_pos _) hp
  have hh i := Nat.le_trans (Nat.div_le_self (z i).q (z i).t)
    (Nat.le_trans (h.qN i) (a i).NW)
  apply (hx.mono (u:=fun i => oneCurve (a i) (z i))
    (fun _ => Nat.le_add_right ..)).usingTable (b:=fun i => 4*(fragments (z i)+1)+1)
  · intro i
    have := Nat.lt_of_lt_of_le (link_small (p.link i)) (a i).NW; omega
  · intro i
    have := Nat.lt_of_lt_of_le (link_small (p.link i)) (a i).NW
    have := hh i; unfold fragments; omega
  · intro i
    exact Nat.le_trans (Nat.le_of_lt (link_small (p.link i)))
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right ..))
  · exact fun i => Nat.le_trans (curveBudget _ (pieces_pos (h.qp i))).2.1 (Nat.le_add_left ..)
  intro J l f hf hc
  have pp := p.pull hf
  exact ((h.pull hf).curve pp.toScalars
    ((h.pull hf).source pp (k:=fun i => k (f i)) (fun _ => hi _) hc)).write.mono
      (fun _ => Nat.le_add_left ..)

def pathTime (a : Band.Params) (z : Path) := a.N+steps z.F (oneCurve a z)

theorem Track.table (h : Track e a z) (p : Dataset e a A) :
    Writes e (fun i => (z i).lc) (fun i => (z i).table (A i))
      (fun i => pathTime (a i) (z i)) (fun i => 32*(a i).W) := by
  have ht : (fun i => (z i).t)=(fun i => (a i).t) := funext h.span
  have hd : Writes e (fun i => selWords (z i).t) (fun i => selTable (z i).t)
      (fun i => (a i).N) (fun i => 32*(a i).W) := by
    have eq1 := congrArg (fun x : I → Nat => fun i => selWords (x i)) ht
    have eq2 := congrArg (fun x : I → Nat => fun i => selTable (x i)) ht
    rw [eq1,eq2]
    exact p.selectTable _
  apply hd.append
  apply Writes.grid h.F
  exact fun hf hk hi => (h.pull hf).row (p.pull hf) hk hi

end RangeMode.AG
