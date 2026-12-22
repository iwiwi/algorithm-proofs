module

public import RangeMode.AgMeetLink

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
variable {I : Type} {e : Env I} {m : I → Mem} {v : I → List Nat}
  {n d l x y t : I → Nat} {u z : I → Tape}

theorem RandomList.copy (h : RandomList e v) (he : Room e) :
    Emit e v (fun i => (v i).length) := by
  apply Emit.casesLE h.1 (Know.zero e)
  · let P := fun i => (v i).length≤0
    have hf := e.on_refines (Subtype.val : Subtype P → I)
    apply ((h.pull hf).emit (he.pull hf) ?_).atTime 2
    · intro i; omega
    intro i
    have hz : (v i.val).length≤0 := i.property
    exact Nat.lt_of_le_of_lt (by change (v i.val).length+1≤2; omega) ((he.pull hf).width i)
  intro J g f d hf hp
  have hv := (h.pull (e.on_refines _)).pull hf
  have hm : ∀ i, 0<(v (f i).val).length := fun i => (f i).property
  let w := fun i => v (f i).val
  have ha : Region g d (fun i => d i+1) (fun i => (w i).length) := by
    refine ⟨hp.room,fun i => Nat.le_succ_of_le (hp.low i),fun _ => Nat.le_succ _,
      fun i => ?_,hp.base.add hp.prefix.one (hp.room.atWord (fun i => ?_)),hv.1⟩
    · have := hp.fit i; dsimp only at this; unfold w; omega
    have := hp.fit i; dsimp only at this; have := hm i; omega
  have hb := ha.constant hv.2
  have hc := ha.intact (fun i => nth (w i))
  have hd := hp.room.replace (fill g (fun i => d i+1) (fun i => (w i).length)
    (fun i => nth (w i)))
  have hh := Act.write hd (hp.base.pull hc) ((hv.1.pull hc).eval (fun i => (w i).length)) hp.low
    (fun i => by change d i<g.seen i; have := hp.fit i; omega)
  apply (hb.thenDo hh).congr
  intro i k _
  change put (spill (g.m i) (d i+1) (w i)) (d i) (w i).length k =
    spill (g.m i) (d i) (recode (w i)) k
  rw [put_spill _ _ _ _ _ (by omega),recode,spill_cons]

theorem Reader.emit (h : Reader e m) (he : Room e) (hn : Know e n) :
    Emit e (fun i => bundle (n i) (Sift.read (n i) (m i)).val)
      (fun i => (Sift.read (n i) (m i)).time) := by
  apply Emit.mono (Emit.independent
    (s:=fun i j => ((Sift.read (n i) (m i)).val j).length) hn ?_)
  · intro i
    simp only [Sift.read,Sift.readRow,List.length_map,List.length_range]; omega
  intro J g f j hf hj _
  exact (((h.pull hf).atIndex (hn.pull hf) hj).row (he.pull hf)).copy (he.pull hf)

theorem Instant.compose (h : Instant e u) (k : Instant e z) :
    Instant e (fun i j => u i (z i j)) :=
  ⟨fun hf hj => h.get hf (k.get hf hj)⟩

theorem Eval.pin (h : Eval e x t) (l : I → Nat)
    (k : ∀ {g : Env I}, Refines e g id → Know (g.showing l) x → Eval g y t) :
    Eval e y t := h.thenEval (k (e.next_refines x) (Know.bound (e.showing l) x))

end RangeMode.AG
