module

public import RangeMode.AgClipBill

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet

def tagged (a : Band.Params) (m X : Tape) (c : Nat) : Tape :=
  fun k => (X k+c)%m (k/a.bins.width)

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {u : I → Tint.Family} {v : I → Tint.Card} {m : I → Tape} {c j k s : I → Nat}
  {x : I → Tint.Job} {y : I → Tint.Raw} {l r f : I → Items}

theorem CardData.label (h : CardData e a v) (p : Moduli e a m)
    (hc : Know e c) (hu : ∀ i, c i≤(a i).N) :
    BinInput e a (fun i => (v i).choose)
      (fun i => tagged (a i) (m i) (v i).val (c i)) := by
  refine ⟨h.toScalars,h.marks,?_⟩
  intro J g f k hf hk hi
  have hx := (h.value.pull hf).atKey hk
  have hy := hx.add (hc.pull hf) ((h.toScalars.pull hf).broad (fun i => by
    have := h.bounded (f i) (k i); have := hu (f i); omega))
  exact (hy.mod ((p.pull hf).atBin hk hi)).eval _

theorem CardData.unshifted (h : CardData e a v) (p : Moduli e a m) :
    BinInput e a (fun i => (v i).choose)
      (fun i => tagged (a i) (m i) (v i).val 0) :=
  h.label p (Know.zero e) (fun _ => Nat.zero_le _)

structure JobData (e : Env I) (a : I → Band.Params) (x : I → Tint.Job) : Prop where
  left : BinInput e a (fun i => (x i).S) (fun i => (x i).X)
  right : BinInput e a (fun i => (x i).T) (fun i => (x i).Y)
  third : BinInput e a (fun i => (x i).F) (fun i => (x i).X)

theorem FamilyPlan.job (h : FamilyPlan e a j u) (v : RawData e a y) (p : Moduli e a m) :
    JobData e a (fun i => (y i).job (h.kit i) (m i)) :=
  ⟨v.left.unshifted p, v.right.label p v.shift v.limit,
    ⟨h.toScalars,v.third,(v.left.unshifted p).val⟩⟩

theorem FamilyPlan.clipQuote (h : FamilyPlan e a j u) (hl : ItemData e a l)
    (hr : ItemData e a r) (hf : ItemData e a f) (hs : Know e s)
    (hi : ∀ i, s i<(a i).bins.seeds) :
    ModVal e (fun i => (h.kit i).z.quote (l i) (r i) (f i) (s i)) (fun i => (a i).Z^13) := by
  unfold ModVal
  apply ((hl.level.raiseZ (by decide : 5≤13))).letVal
  intro g hg h₁
  apply ((hr.level.pull hg).mono (fun _ => (a _).power (by decide))).letVal
  intro G hG h₂
  have hm := hg.trans hG
  apply ((hf.level.pull hm).mono (fun _ => (a _).power (by decide))).letVal
  intro w hw h₃
  have ha := hm.trans hw
  have z := (h.pull ha).tile (((h₁.pull hG).pull hw).max (h₂.pull hw)) h₃ (hs.pull ha) hi
  have hh := ((ModVal.lit _ 256 _).mul (z.stats.t.modVal _)).add
    (z.bill (hl.pull ha) (hr.pull ha) (hf.pull ha))
  exact Eval.congr hh.ring (fun i => by rw [ha.same]; rfl)

theorem FamilyPlan.localCost (h : FamilyPlan e a j u) (v : JobData e a x)
    (hk : Know e k) (hu : ∀ i, k i<(a i).bins.groups) (hs : Know e s)
    (hi : ∀ i, s i<(a i).bins.seeds) :
    Eval e (fun i => (x i).localCost (h.kit i) (k i) (s i)) (fun i => (a i).Z^24) := by
  have hx := h.clipQuote (v.left.items hk hu) (v.right.items hk hu) (v.third.items hk hu) hs hi
  refine (hx.recover (h.nat ?_)).raiseZ (by decide)
  intro i
  have ht := (x i).ceiling (h.kit i) (k i) (s i)
  change _ ≤ (a i).bins.Z^4 at ht
  rw [(a i).binsZ] at ht
  exact Nat.le_trans ht (powerN _ (by decide))

end RangeMode.AG
