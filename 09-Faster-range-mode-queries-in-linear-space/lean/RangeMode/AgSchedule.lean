module

public import RangeMode.AgTiming

@[expose] public section

namespace RangeMode.AG
open Bulk Packet

structure Side (A : Band.Params) (H : Index) (q : Nat) (F : Core → Nat) : Prop
    extends Extent A H q where
  group : H.g=2^(16*A.c.G)
  ratio : H.r=2^A.c.beta (F A.c)
  chunks : H.C=2^(innerSize A-A.H.depth-widthExp A F)
  lanes : H.lanes=A.H.z

theorem sideA (A : Band.Params) : Side A A.H.A A.H.r Core.x :=
  ⟨extentA A,rfl,rfl,rfl,A.H.az⟩

theorem sideB (A : Band.Params) : Side A A.H.B A.H.c Core.y :=
  ⟨extentB A,rfl,rfl,rfl,A.H.bz⟩

theorem ratio_pos (H : Index) : 0<H.g := Base.factor_pos H.split

theorem volume_eq (H : Index) :
    H.L.volume H.k H.s = (H.g^H.k*H.width)*H.r^H.s := by
  rw [Base.volume,(Base.split_raw H.split).2,Nat.mul_pow]; rfl

theorem stride_eq (H : Index) :
    H.L.stride H.k H.s=H.L.raw^H.k/H.g^H.s := by
  rw [Base.stride,H.split,Nat.mul_div_cancel _ H.L.hr]

variable {I : Type} {e : Env I} {a : I → Band.Params} {H : I → Index}
  {q : I → Nat} {F : Core → Nat}

structure Scheduled (e : Env I) (a : I → Band.Params) (H : I → Index)
    (q : I → Nat) (F : Core → Nat) : Prop where
  clocks : Timing e a
  fixed : ∃ T b, ∀ i, (H i).t=T ∧ (H i).L=b
  side : ∀ i, Side (a i) (H i) (q i) F
  dim : ∀ c, F c≤c.x+c.y
  slope : ∀ c : Core, c.beta (F c)≤c.beta c.x+c.beta c.y
  pre : Know e q

theorem Scheduled.count (h : Scheduled e a H q F) : Know e (fun i => (H i).C) :=
  (h.clocks.chunks F h.slope).congr (fun i => (h.side i).chunks.symm)

theorem Scheduled.width (h : Scheduled e a H q F) : Know e (fun i => (H i).width) :=
  (h.clocks.z.div h.count).congr (fun i => by
    rw [←(h.side i).lanes,Index.lanes,Nat.mul_div_cancel_left _ (H i).hc])

theorem Scheduled.stride (h : Scheduled e a H q F) :
    Know e (fun i => (H i).L.stride (H i).k (H i).s) := by
  have hp := h.clocks.Gpower h.clocks.period (fun _ => period_k _)
  apply (((h.clocks.inputSize.div h.pre).div h.count).div hp).congr
  intro i
  have hi := h.side i
  rw [←hi.product,Nat.mul_div_cancel_left _ hi.qpos,Nat.mul_div_cancel_left _ (H i).hc,
    stride_eq,hi.group,hi.S]

theorem Scheduled.volume (h : Scheduled e a H q F) :
    Know e (fun i => (H i).L.volume (H i).k (H i).s) := by
  have hg := h.clocks.Gpower h.clocks.K (fun _ => Nat.le_refl _)
  have hr := h.clocks.sharing F h.dim
  have hv (i : I) := Nat.le_trans (h.side i).vol (h.side i).raw
  have hw : Word e (fun i => (2^(16*(a i).c.G))^(a i).H.k * (H i).width *
      2^((a i).c.beta (F (a i).c)*periods (a i))) := by
    apply h.clocks.square
    intro i
    have hi := hv i
    rw [volume_eq,(h.side i).group,(h.side i).K,(h.side i).ratio,(h.side i).S,←Nat.pow_mul 2 ((a i).c.beta (F (a i).c))] at hi
    exact hi
  apply ((hg.mul h.width (hw.le (fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))).mul
    hr hw).congr
  intro i
  rw [volume_eq,(h.side i).group,(h.side i).K,(h.side i).ratio,(h.side i).S,←Nat.pow_mul 2 ((a i).c.beta (F (a i).c))]

theorem Scheduled.data (h : Scheduled e a H q F) : IndexData e H q := by
  have s := h.clocks
  refine ⟨s.room,h.fixed,s.K.congr (fun i => (h.side i).K.symm),
    s.period.congr (fun i => (h.side i).S.symm),h.count,h.width,h.stride,h.volume,
    s.square (fun i => (h.side i).base),?_,s.square (fun i => (h.side i).raw),
    s.nat (fun i => (h.side i).codes),s.word (fun i => Nat.lt_of_le_of_lt
      (h.side i).work (limbs (by decide))),?_,?_⟩
  · exact s.nat (fun i => by rw [(h.side i).M]; exact tile_size _)
  · exact s.nat (fun i => by rw [(h.side i).row]; exact (a i).QN)
  exact s.nat (fun i => by rw [(h.side i).col]; exact Nat.le_trans (a i).dq (a i).QN)

theorem Timing.left (h : Timing e a) :
    Scheduled e a (fun i => (a i).H.A) (fun i => (a i).H.r) Core.x := by
  refine ⟨h,?_,fun _ => sideA _,fun _ => Nat.le_add_right ..,fun _ => Nat.le_add_right ..,h.rows⟩
  obtain ⟨c,hc⟩ := h.fixed
  let T := (Bulk.left c.m).grouped c.h
  refine ⟨T,T.base (2^c.beta c.x) (Nat.pow_pos (by decide)),?_⟩
  intro i
  unfold Band.Params.H
  rw [hc]
  exact ⟨rfl,rfl⟩

theorem Timing.right (h : Timing e a) :
    Scheduled e a (fun i => (a i).H.B) (fun i => (a i).H.c) Core.y := by
  refine ⟨h,?_,fun _ => sideB _,fun _ => Nat.le_add_left ..,fun _ => Nat.le_add_left ..,h.cols⟩
  obtain ⟨c,hc⟩ := h.fixed
  let T := (Bulk.right c.m).grouped c.h
  refine ⟨T,T.base (2^c.beta c.y) (Nat.pow_pos (by decide)),?_⟩
  intro i
  unfold Band.Params.H
  rw [hc]
  exact ⟨rfl,rfl⟩

theorem Timing.product (h : Timing e a) : ProductData e (fun i => (a i).H) :=
  ⟨h.left.data,h.right.data,h.rows,h.cols,h.z,
    h.word (fun i => Nat.lt_of_le_of_lt (leaf_small (a i)) (limbs (by decide)))⟩

end RangeMode.AG
