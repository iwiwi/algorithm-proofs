module
public import Reach.ReplayScene

@[expose] public section

/-! Equality of the native evaluator’s bit and the mathematical output of the RAM procedure, for every legal phase and temporary query. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Process Poll
variable {g : Source} {A : Arcs} {u : Cmd} {L : List Cmd} {R a b h n : Nat}
  {Z : Rails.Overlay} {x y : Nat}

theorem Holds.point (q : Holds g L Z) (t : Valid g L) (l : mention L x) (r : mention L y) :
    Path (Wave.arc (Poll.graph g L (period g.n) (period g.n) (eighth g.n) (top g) .tip Z))
      (node g x) (node g y) ↔ Path (still g.raw L) x y := by
  obtain ⟨c⟩ := Apex.component g
  have p := period_pos g.n
  obtain ⟨_,m⟩ := Apex.base c p
  have d := exit m (ready g p) (pins_live p t) (period_ge _) (switched_on c L) q
  obtain ⟨z,e,i⟩ := aligned c (t.lt l)
  obtain ⟨w,f,j⟩ := aligned c (t.lt r)
  rw [Poll.graph,d _ _ (pins_cover l) (pins_cover r),node,node,←i,←j,m.transmit]
  exact ⟨fun v => e ▸ f ▸ image_path c v,fun v => travel c v e f⟩

theorem Holds.answer (q : Holds g L Z) (t : Valid g (u::L)) (k : u.1 = 3) :
    (layout g).query Z L u = Wave.reach (Process.replay g.raw L) u.2.1 u.2.2 := by
  have z := q.step t
  have e : Wave.arc (Process.replay g.raw L) = target g.raw L :=
    funext fun _ => funext fun _ => propext (replay_mem ..)
  simp only [Scene.query,visits_eq]
  change Wave.reach (Poll.graph g (u::L) (period g.n) (period g.n) (eighth g.n) (top g) .tip
    ((layout g).patch Z L u) ++ placed g (u::L)) (node g u.2.1) (node g u.2.2) = _
  apply Bool.eq_iff_iff.mpr
  rw [Wave.reach_spec,Wave.reach_spec,e]
  refine (pasted (fun _ _ => z.point t) ⟨u,.head _,.inl rfl⟩
    ⟨u,.head _,.inr rfl⟩).trans ?_
  rw [ignore_read k]

theorem Holds.same_query (q : Holds g L Z) (t : Valid g (u::L)) (k : u.1 = 3) :
    (layout g).query Z L u = Poll.back g u L := by
  rw [q.answer t k]
  exact (result_exact (period_pos g.n) (period_ge g.n) (eighth g.n) (Poll.height g.n) t k).symm

end Reach.Replay
