module

public import RangeMode.AgWalk

@[expose] public section

namespace RangeMode.AG
open Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {l x y c d : I → Nat}
  {A : I → List Nat} {m : I → Mem}

def productMem (a : Band.Params) (m : Mem) (c d : Nat) :=
  view (view (view m (Dense.fieldWords a.core)) (c*(a.groups*a.H.body))) (d*a.H.body)

theorem Scalars.productMem (h : Scalars e a) (hm : Reader e m)
    (hc : Know e c) (hd : Know e d) (hb : Know e (fun i => (a i).H.body)) :
    Reader e (fun i => AG.productMem (a i) (m i) (c i) (d i)) :=
  ((hm.move h.fields).move
    (hc.addr.mul (h.groups.capProduct hb h.room) h.room)).move (hd.capProduct hb h.room)

theorem Guide.probe (h : Guide e a l) (p : Indexing (e.showing l) a A)
    (hm : Reader (e.showing l) m) (hx : Know e x) (hy : Know e y)
    (hc : Know (e.showing l) c) (hd : Know (e.showing l) d)
    (hb : Know (e.showing l) (fun i => (a i).H.body))
    (hi : ∀ i, x i<(a i).Q) (hj : ∀ i, y i<(a i).Q) :
    RingEval e (fun i => signedProbe (a i) (A i) (m i) (x i) (y i) (c i) (d i))
      (fun i => probeTime (a i)) := by
  have hs := h.fixed.toScalars
  have f := Factors.mk h.fixed.product (p.left hs hm hc) (p.right hs hm hc hd)
    (hs.productMem hm hc hd hb)
  exact h.product f hx hy (fun i => Nat.lt_of_lt_of_eq (hi i)
    ((a i).framed.1.trans (a i).GQ).symm)
    (fun i => Nat.lt_of_lt_of_eq (hj i) ((a i).framed.2.1.trans (a i).GQ).symm)

theorem Guide.signed (h : Guide e a l) (p : Indexing (e.showing l) a A)
    (hm : Reader (e.showing l) m) (hx : Know e x) (hy : Know e y)
    (hc : Know e c) (hd : Know e d) (hi : ∀ i, x i<(a i).Q) (hj : ∀ i, y i<(a i).Q) :
    RingEval e (fun i => signedProbe (a i) (A i) (m i) (x i) (y i) (c i) (d i))
      (fun i => probeTime (a i)) := by
  let b := fun i => (a i).H.body
  let g := ((e.next c).next d).next b
  have hf : Refines e g id := ((e.next_refines c).trans ((e.next c).next_refines d)).trans
    (((e.next c).next d).next_refines b)
  have hh := h.spare.short hf
  have cc : Know (g.showing l) c := ((Know.bound (e.showing l) c).next d).next b
  have dd : Know (g.showing l) d := (Know.bound ((e.showing l).next c) d).next b
  have bb : Know (g.showing l) b := Know.bound (((e.showing l).next c).next d) b
  apply (hc.eval _).thenEval
  apply ((hd.next c).eval _).thenEval
  apply ((h.body.next₂ c d).mono (s:=fun i => probeTime (a i)) (fun _ => header_budget _)).thenEval
  exact (h.pull hf).probe (p.pull hh) (hm.pull hh) (hx.pull hf) (hy.pull hf) cc dd bb hi hj

theorem Guide.probes (h : Guide e a l) (p : Indexing (e.showing l) a A)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (Dense.words (a i).core) (m i)
      (Dense.image (a i).core ((a i).common.P (A i))))
    (hx : Know e x) (hy : Know e y) (hi : ∀ i, x i<(a i).Q) (hj : ∀ i, y i<(a i).Q) :
    Probes e a A m x y (fun i => probeTime (a i)) := by
  constructor
  intro J g f c d hf hc hd hl hr
  have hg := h.pull hf
  have hh := h.spare.short hf
  exact probe_eval hg.clock.toScalars (fun _ => ha _) (fun _ => hi _) (fun _ => hj _)
    hl hr hd (hg.signed (p.pull hh) (hm.pull hh) (hx.pull hf) (hy.pull hf) hc hd
      (fun _ => hi _) (fun _ => hj _))

theorem Guide.dense (h : Guide e a l) (p : Indexing (e.showing l) a A)
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (Dense.words (a i).core) (m i)
      (Dense.image (a i).core ((a i).common.P (A i))))
    (hx : Know e x) (hy : Know e y) (hi : ∀ i, x i<(a i).Q) (hj : ∀ i, y i<(a i).Q) :
    Eval e (fun i => (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)).val)
      (fun i => (a i).B) := by
  obtain ⟨c,hc⟩ := h.fixed.fixed
  exact (h.probes p hm ha hx hy hi hj).linear hc h.clock.toScalars (p.pull h.spare.freeze)
    (hm.pull h.spare.freeze) hx hy

end RangeMode.AG
