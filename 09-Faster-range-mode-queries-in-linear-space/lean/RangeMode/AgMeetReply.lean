module

public import RangeMode.AgMeetRequest

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {c j k b s : I → Nat}

theorem LocalShape.codesN (h : LocalShape e a p) (i : I) {j : Nat} (hi : j≤(p i).depth) :
    (p i).codes j≤(a i).N := by
  apply Nat.le_trans (Meet.Shape.sent hi); rw [h.zeq]; exact powerN _ (by decide)

theorem LocalShape.codeCount (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Know e (fun i => (p i).codes (j i)) :=
  h.stats.Z.mul (h.send hj hi).size (h.nat (fun _ => h.codesN _ (hi _)))

theorem LocalShape.receive (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth)
    (hc : Know e c) (hb : Know e b) (hu : ∀ i, b i<(p i).codes (j i))
    (hk : Know e k) (hl : ∀ i, k i<(p i).a (j i)) :
    Eval e (fun i => (p i).receive (j i) (c i) (b i) (k i)) (fun i => (a i).Z^5) := by
  have hs := h.send hj hi
  apply (h.fieldRank hj hi hc hk hl).letVal
  intro g hf hr
  have hv := (hs.pull hf).elem ((hb.mod hs.size).pull hf) hr
    (fun _ => (Dense.rank_eq (hl _) _).1)
  apply (((hb.div hs.size).pull hf).eval _).add
    ((hv.raiseZ (by decide)).sub (hr.eval _))
  apply (h.toScalars.pull hf).broad
  intro i; simp only [id]
  have he := hs.elemN i (b i%((p i).send (j i)).size)
    (Dense.rank ((p i).a (j i)) ((p i).field (j i) (c i)) (k i))
  have hu' := Nat.le_trans (Nat.div_le_self (b i) ((p i).send (j i)).size)
    (Nat.le_trans (Nat.le_of_lt (hu i)) (h.codesN _ (hi i)))
  omega

theorem Seeded.reply (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i≤(p i).r)
    (hc : Know e c) (hb : Know e b) (hu : ∀ i, b i<(p i).codes (j i)) :
    Eval e (fun i => (p i).reply (fun x => bit ((l i).find (p i) (s i) (j i) x))
      (j i) (c i) (b i)) (fun i => (a i).Z^11) := by
  have hd i : j i≤(p i).depth := Nat.le_succ_of_le (hi i)
  unfold Meet.Shape.reply
  refine (Access.pack (t:=fun i => (a i).Z^9) ?_ h.room (h.stats.a hj hd) h.room.two ?_
    (h.replyWord hd)).mono (fun _ => LocalStep _ (h.lenZ _ _))
  · constructor
    intro J g f k hf hk hl
    have a' := h.pull hf
    have hh := a'.receive (hj.pull hf) (fun _ => hd _) (hc.pull hf) (hb.pull hf)
      (fun _ => hu _) hk hl
    apply (hh.raiseZ (by decide : 5≤9)).letVal
    intro w hw hx
    have b' := a'.pull hw
    have hp := (h.codec hj hd).len hc
    have ht := Flag.lt b'.room (hk.pull hw) (hp.pull (hf.trans hw))
    have hm := b'.find (u.pull (hf.trans hw)) (hj.pull (hf.trans hw)) (fun _ => hi _) hx
    apply ((ht.atTime _).ite (hm.bit.mod (b'.room.two.eval _)) ((Know.zero _).eval _)).congr
    intro i; simp [id]
  intro i y _
  split
  · exact Nat.mod_lt _ (by decide)
  exact Nat.zero_lt_succ _

end RangeMode.AG
