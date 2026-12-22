module

public import RangeMode.AgPacketBounds

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Bulk Packet

variable {I : Type} {e : Env I} {a : I → Band.Params} {H : I → Index}
  {q : I → Nat} {F : Core → Nat} {X Y : I → Matrix}

theorem Scheduled.make (h : Scheduled e a H q F)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hw : ∀ i, Tight (a i) ((H i).space (q i)) ((H i).build (X i))) :
    Writes e (fun i => (H i).space (q i)) (fun i => (H i).build (X i))
      (fun i => productWork (a i)) (fun i => 12*(a i).W) := by
  have he := h.data.generate h.pre (hx.cast (fun i => (h.side i).row)
    (fun i => (h.side i).col)) (fun i z hz => by rw [h.clocks.width]; exact hw i z hz)
  apply (he.mono (fun i => (h.side i).setup)).space
  intro i
  have hd := (h.side i).buffer (h.dim _) (h.slope _)
  have hl := Nat.le_trans (a i).dq (Nat.le_trans (a i).QN (a i).NW)
  have := Wp (a i)
  omega

theorem Timing.productBuild (h : Timing e a)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hy : Entries e (fun i => (a i).Q) (fun i => (a i).d) Y)
    (mx : ∀ i, Mat (X i) 1) (my : ∀ i, Mat (Y i) 1) :
    Writes e (fun i => (a i).H.body) (fun i => (a i).H.build (X i) (Y i))
      (fun i => productWork (a i)) (fun i => 12*(a i).W) := by
  have hw i := product_tight (a i) (mx i) (my i)
  exact (h.left.make hx (fun i => (hw i).first)).join
    ((h.right.make hy (fun i => (hw i).last.first)).join
      (h.writeTree hx hy (fun i => (hw i).last.last)))

end RangeMode.AG
