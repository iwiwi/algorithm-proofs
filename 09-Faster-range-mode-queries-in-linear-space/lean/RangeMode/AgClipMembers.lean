module

public import RangeMode.AgLargeCards

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
    {j k s : I → Nat} {l : I → Items} {x : I → List Nat}

theorem LocalClip.members (h : LocalClip e a p s) (v : ItemData e a l) (hj : Know e j) :
    Produces e (fun i => (p i).box.members ((p i).mask (l i) (s i)) (j i))
      (fun i => (a i).Z^13) (fun _ => 0) := by
  have hx : Scans e a (fun i => (p i).H)
      (fun i => (p i).box.inGroup ((p i).mask (l i) (s i)) (j i)) 11 := by
    constructor
    intro J g f k hf hk hi
    have b := h.pull hf
    apply (((h.markers v).test hf hk hi).raiseZ (by decide : 9≤11)).and
    apply (b.group (v.pull hf) hk (fun i => Nat.le_of_lt (hi i))).letVal
    intro r hr ht
    exact (Flag.eq (b.room.pull hr) ht (hj.pull (hf.trans hr))).atTime _
  exact (hx.list h.spec.H _).mono (fun i => LocalStep _ (h.HZ i))

theorem RandomList.lower (h : RandomList e x) (hj : Know e j) :
    RandomList e (fun i => (x i).map fun k => k-j i) := by
  refine ⟨h.1.congr (by simp),⟨?_⟩⟩
  intro J g f k hf hk hi
  have hl i := hi i
  simp only [List.length_map] at hl
  apply (((h.pull hf).cell hk hl).sub (hj.pull hf)).congr
  intro i; rw [nth_in (hl i),nth_in (hi i),List.getElem_map]

theorem LocalClip.base (h : LocalClip e a p s)
    (hx : RandomList e (fun i => (p i).box.members ((p i).mask (l i) (s i)) (j i))) :
    Know e (fun i => (p i).box.base ((p i).mask (l i) (s i)) (j i)) := by
  apply ((hx.padded (Know.zero _)).floorDiv h.spec.width).congr
  intro i
  unfold Clip.Panel.base
  cases (p i).box.members ((p i).mask (l i) (s i)) (j i) <;> rfl

theorem LocalClip.encoding (h : LocalClip e a p s)
    (hx : RandomList e (fun i => (p i).box.members ((p i).mask (l i) (s i)) (j i))) :
    Eval e (fun i => (p i).box.encode ((p i).mask (l i) (s i)) (j i))
      (fun i => (a i).Z^3) := by
  have hb := h.base hx
  have hm := h.after.encoding (hx.lower hb) (fun _ => Clip.Panel.width ..)
  apply hm.letVal
  intro g hf hc
  have u := h.pull hf
  refine (((hb.pull hf).addr.pair hc.addr u.after.size.addr u.room).know
    (u.nat ?_)).eval _
  intro i
  have ht := (p (id i)).roomH
  rw [u.zeq] at ht
  exact Nat.le_trans (Nat.le_of_lt (Clip.Panel.encode_lt _ _ _))
    (Nat.le_trans ht (powerN _ (by decide)))

theorem LocalClip.encoded (h : LocalClip e a p s) (v : ItemData e a l) (hj : Know e j) :
    Writes e (fun _ => 1)
      (fun i _ => ((p i).box.encode ((p i).mask (l i) (s i)) (j i) : Int))
      (fun i => (a i).Z^13) (fun i => 4*(a i).Z) := by
  have ht i := Nat.le_trans (List.length_filter_le
    ((p i).box.inGroup ((p i).mask (l i) (s i)) (j i)) (List.range (p i).H))
    (Nat.le_trans (Nat.le_of_eq List.length_range) (h.HZ i))
  have hu i : ((p i).box.members ((p i).mask (l i) (s i)) (j i)).length≤(a i).Z := ht i
  refine Writes.usingTable (h.members v hj) (b:=fun _ => 0) ?_ ?_ ?_
    (fun _ => Zpower_pos ..) ?_
  · intro i; have := hu i; dsimp only; omega
  · intro i; have := hu i; have := twoZ (a i); dsimp only; omega
  · exact fun i => Nat.le_trans (hu i) (Nat.le_self_pow (by decide) _)
  intro J g f hf hx
  exact Writes.single (h.room.pull hf)
    (((h.pull hf).encoding (j:=fun i => j (f i)) (l:=fun i => l (f i)) hx.list).raiseZ (by decide))

end RangeMode.AG
