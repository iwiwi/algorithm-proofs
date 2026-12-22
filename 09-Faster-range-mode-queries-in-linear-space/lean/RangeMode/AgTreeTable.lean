module

public import RangeMode.AgSampleCache

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits

variable {I : Type} {e : Env I} {n a b c j k u : I → Nat} {v : I → Nat → Tape}

theorem get_past (h : Access e u (fun i => grid (n i) (v i)) (fun _ => 0))
    (he : Room e) (hw : Word e u) (hn : Know e n)
    (hj : Know e j) (hk : Know e k)
    (hl : ∀ i, j i<u i/n i) (hi : ∀ i, k i<n i) :
    Know e (fun i => v i (j i) (k i)) := by
  have hb i : pair (n i) (j i) (k i) < u i :=
    line_bound ((Nat.le_div_iff_mul_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (hi i))).mp (hl i)) (hi i)
  have hu := (hj.addr.pair hk.addr hn.addr he).know (hw.le (fun i => Nat.le_of_lt (hb i)))
  apply Know.congr (h.get (Refines.refl _) hu hb)
  intro i; exact grid_cell _ _ (hi i)

theorem Recurrence.past (h : Recurrence e n v a b c) (he : Room e) (hu : Know e u)
    (hw : Word e (fun i => n i*n i))
    (hi : ∀ i, u i<n i*n i)
    (r : Access e u (fun i => grid (n i) (v i)) (fun _ => 0)) :
    Know e (fun i => grid (n i) (v i) (u i)) := by
  let j := fun i => u i/n i
  let k := fun i => u i%n i
  have hj : Know e j := hu.div h.N
  have hk : Know e k := hu.mod h.N
  have hjn i : j i<n i := (Nat.div_lt_iff_lt_mul (h.pos _)).mpr (hi i)
  have hkn i : k i<n i := Nat.mod_lt _ (h.pos i)
  change Know e (fun i => v i (j i) (k i))
  apply Know.casesLE hk (Know.zero e)
  · have hf := e.on_refines (Subtype.val (p:=fun i => k i≤0))
    apply Know.congr (h.first.get hf (hj.pull hf) (fun i => hjn i.val))
    intro i; rw [Nat.eq_zero_of_le_zero i.property]
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<k i))
  apply Know.casesLE (hj.pull hf) (Know.zero _)
  · apply ((h.C.pull hf).cut _).congr
    intro i
    have ht := h.edge i.val.val (k i.val.val-1)
    rw [Nat.sub_add_cancel i.val.property] at ht
    rw [Nat.eq_zero_of_le_zero i.property]; exact ht.symm
  have hg := hf.trans ((e.cut (fun i => 0<k i)).on_refines
    (Subtype.val (p:=fun i => 0<j i.val)))
  have get {t} := get_past (k:=t) (r.pull hg) (he.pull hg)
    ((hw.le (fun i => Nat.le_of_lt (hi i))).pull hg) (h.N.pull hg)
    ((hj.pull hg).sub (he.pull hg).one)
  have hx := get (hk.pull hg) (fun i => Nat.sub_lt i.property (by decide)) (fun _ => hkn _)
  have hy := get ((hk.pull hg).sub (he.pull hg).one)
    (fun i => Nat.sub_lt i.property (by decide))
    (fun _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hkn _))
  have eq (i) (hj0 : 0<j i) (hk0 : 0<k i) :
      v i (j i) (k i)=a i*v i (j i-1) (k i)+b i*v i (j i-1) (k i-1) := by
    have ht := h.step i (j i-1) (k i-1)
    rwa [Nat.sub_add_cancel hj0,Nat.sub_add_cancel hk0] at ht
  have hv (i) := h.word i _ _ (hjn i) (hkn i)
  apply Know.congr (((h.A.pull hg).addr.mul hx.addr (he.pull hg)).add
    ((h.B.pull hg).addr.mul hy.addr (he.pull hg)) (he.pull hg) |>.know ?_)
  · intro i; exact (eq _ i.property i.val.property).symm
  intro i; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (eq _ i.property i.val.property).symm) (hv i.val.val)

def sizesTape (b : Band.Params) : Mem := fun u => (grid (order b) (nodesAt b) u : Int)

variable {J : Type} {g : Env J} {f : J → I} {p : I → Band.Params}

structure PreparedTree (e : Env I) (p : I → Band.Params) : Prop extends Timing e p where
  cache : Cached e (fun i => workSquare (p i)) (fun i => sizesTape (p i))

theorem PreparedTree.pull (h : PreparedTree e p) (hf : Refines e g f) :
    PreparedTree g (fun i => p (f i)) := ⟨h.toTiming.pull hf,h.cache.pull hf⟩

theorem PreparedTree.nodes (h : PreparedTree e p) (hj : Know e j) (hk : Know e k)
    (hi : ∀ i, j i<AG.order (p i)) (hl : ∀ i, k i<AG.order (p i)) :
    Know e (fun i => nodesAt (p i) (j i) (k i)) :=
  Cached.pair (v:=fun i => nodesAt (p i)) h.cache h.room h.order hj hi hk hl

theorem PreparedTree.table (h : PreparedTree e p) :
    Know e (fun i => (p i).H.table) :=
  h.nodes h.depth h.shared (fun _ => Nat.lt_succ_self _)
    (fun _ => Nat.lt_succ_of_le (shared_small _))

theorem work_le (b : Band.Params) : workSquare b≤b.Z^2 := by
  rw [Nat.pow_two]; exact Nat.mul_le_mul (order_Z b) (order_Z b)

theorem work_thin (b : Band.Params) : workSquare b*workSquare b≤thinWork b := by
  apply Nat.le_trans (Nat.mul_le_mul (work_le b) (work_le b))
  rw [←Nat.pow_add]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.mul_pos b.qp (tileSpan_pos _)) (tileSpan_pos _)))
    (thin_tileSpan b (by decide))

theorem thin_square (b : Band.Params) : workSquare b≤thinWork b :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    (work_thin b)

theorem Timing.nodeTable (h : Timing e p) :
    Writes e (fun i => workSquare (p i)) (fun i => sizesTape (p i))
      (fun i => thinWork (p i)) (fun i => 2*workSquare (p i)+1) := by
  have hw := h.word (x:=fun i => workSquare (p i)) (fun _ => square_word _)
  apply Writes.mono _ (fun i => work_thin (p i))
  apply Writes.history (v:=fun i => grid (AG.order (p i)) (nodesAt (p i)))
    (h.order.mul h.order hw) (fun _ => Nat.le_refl _)
  intro J g f j hf hj hi r
  exact ((h.tree.pull hf).past (h.room.pull hf) hj (hw.pull hf) hi r).eval _

end RangeMode.AG
