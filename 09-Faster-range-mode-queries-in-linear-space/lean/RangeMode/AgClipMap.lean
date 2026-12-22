module

public import RangeMode.AgClipTransition

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

theorem clip_pos (p : Clip.Tile) : 0<p.box.one ∧ 0<p.box.widthCodes ∧ 0<p.box.widthRow := by
  have ha : 0<p.box.one := Nat.add_pos_left (by decide) _
  have hb : 0<p.box.widthCodes := Nat.mul_pos (Nat.mul_pos p.box.hp p.box.q.sp) ha
  exact ⟨ha,hb,Nat.mul_pos p.box.p.sp hb⟩

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {l : I → Items} {j k s : I → Nat}

/-- The last pack in Map.table is a total function. Decode every
address in the reserved entry, including rows after the live ones. -/
theorem LocalClip.outputCell (h : LocalClip e a p s) (v : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i<(a i).Z^18) :
    Writes e (fun _ => 1)
      (fun i _ => ((p i).map (l i) (s i)).write (k i))
      (fun i => (a i).Z^13) (fun i => 8*(a i).Z) := by
  have hr := hk.mod h.widthRow
  have hc := hr.mod h.widthCodes
  exact h.transition v (hk.div h.widthRow)
    (fun i => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (hi i))
    (hr.div h.widthCodes)
    (fun _ => (Nat.div_lt_iff_lt_mul (clip_pos _).2.1).mpr (Nat.mod_lt _ (clip_pos _).2.2))
    (hc.div h.one)
    (fun _ => (Nat.div_lt_iff_lt_mul (clip_pos _).1).mpr (Nat.mod_lt _ (clip_pos _).2.1))
    (hc.mod h.one) (fun _ => Nat.mod_lt _ (clip_pos _).1)

theorem LocalClip.leading (h : LocalClip e a p s) (v : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i<(a i).Z^18) :
    Eval e (fun i => ((p i).map (l i) (s i)).start (k i))
      (fun i => (a i).Z^13) := by
  have ht := hk.mul h.before.n (h.nat (fun i => Nat.le_trans
    (Zpower_le _ (Nat.le_of_lt (hi i)) (Nat.le_trans (h.nZ i) (oneZ _)))
    (powerN _ (by decide))))
  exact (h.goal v ht).raiseZ (by decide)

theorem LocalClip.mapCell (h : LocalClip e a p s) (v : ItemData e a l)
    (hk : Know e k) (hi : ∀ i, k i<(a i).Z^18) :
    Writes e (fun _ => 1)
      (fun i _ => ((p i).map (l i) (s i)).table (k i))
      (fun i => (a i).Z^13) (fun i => 8*(a i).Z) := by
  have ht := h.spec.n.add h.room.one (h.broad (fun i => by
    have hx : (p i).box.n≤(a i).N := Nat.le_trans (h.numZ i _) (ZN _)
    have := NN (a i); omega))
  apply Writes.casesLE ht hk
  · have hf := e.on_refines (Subtype.val (p:=fun i => (p i).box.n+1≤k i))
    refine ((h.pull hf).outputCell (v.pull hf) ((hk.sub ht).pull hf) (fun i =>
      Nat.lt_of_le_of_lt (Nat.sub_le ..) (hi i.val))).congr ?_
    intro i _ _
    rw [Clip.Panel.Map.table,append,ite_eq_right (Nat.not_lt_of_le i.property)]
  refine (Writes.single (h.room.cut _) ((h.leading v hk hi).cut _)).congr ?_
  intro i _ _
  rw [Clip.Panel.Map.table,append,ite_eq_left i.property]

theorem LocalClip.table (h : LocalClip e a p s) (v : ItemData e a l) :
    Writes e (fun i => (a i).Z^18) (fun i => ((p i).map (l i) (s i)).table)
      (fun i => (a i).Z^31) (fun i => 8*(a i).Z) := by
  refine (Writes.byCell (t:=fun i => (a i).Z^13)
    (h.Zpow 18 (by decide)) (fun _ => Zpower_pos ..) ?_).mono ?_
  · exact fun hf hk hi => (h.pull hf).mapCell (v.pull hf) hk hi
  intro i; exact Zpower_le _ (Nat.le_refl _) (Nat.le_refl _)

end RangeMode.AG
