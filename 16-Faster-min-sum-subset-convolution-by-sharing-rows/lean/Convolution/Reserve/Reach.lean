module

public import Convolution.Reserve.Focus

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

variable {q : Query} {n : Nat} {r : Profile} {t : SplitPlan} {w : Job}
  {a b s : Mask}

/-- Membership here is independent of all table values. A single job
can therefore be used to certify all prefixes of a particular cut. -/
structure Reaches (w : Job) (t : SplitPlan) (a b : Mask) : Prop where
  frozenA : base w a = w.2.2.1
  frozenB : base w b = w.2.2.2
  activeA : pop (free w a) = t.A+t.x
  activeB : pop (free w b) = t.B+t.y
  suffixA : pop (extractBits true w.2.1 (free w a)) = t.x
  suffixB : pop (extractBits true w.2.1 (free w b)) = t.y

theorem receive (ho : 0 < (outer r t).freq) (hs : s.length = r.n)
    (hc : Cut a b s) (ha : pop a = r.a) (hb : pop b = r.b) :
    ∃ w ∈ jobs r t, Reaches w t a b := by
  let o := outer r t
  obtain ⟨D,hD,hl,hx,hy⟩ := o.covered 2 ho hs hc ha hb
  have hd : pop D = t.n := (mem_layer.mp (Block.valid ho hD)).2.trans (active ..)
  have hp : pop (extractBits true D a)=t.A+t.x := by rw [(extract_pop ..).2,meet_comm];exact hx
  have hq : pop (extractBits true D b)=t.B+t.y := by rw [(extract_pop ..).2,meet_comm];exact hy
  obtain ⟨E,hE,_,hu,hv⟩ := (inner t).covered 2 (inner_pos t)
    ((extract_size hl.symm).2.trans (hd.trans (inner_n t).symm)) (hc.extract D true) hp hq
  let f := (extractBits false D a,extractBits false D b)
  have hf : f ∈ frozen r t := by
    have h₁ := extract_sum (hc.len.1.trans hl.symm)
    have h₂ := extract_sum (hc.len.2.trans hl.symm)
    have g := hc.extract D false
    apply member.mpr
    refine ⟨mem_rows.mpr ⟨?_,g.union_eq.symm ▸ g⟩,?_,?_⟩
    · rw [g.union_eq,(extract_size hl.symm).1,inactive ho,hl,hs,hd]
    · change pop (extractBits false D a) = r.a-(t.A+t.x); omega
    · change pop (extractBits false D b) = r.b-(t.B+t.y); omega
  refine ⟨(D,E,f),mem_cross.mpr ⟨hD,mem_cross.mpr ⟨hE,hf⟩⟩,rfl,rfl,hp,hq,?_,?_⟩
  · rw [(extract_pop ..).2,meet_comm]; exact hu
  · rw [(extract_pop ..).2,meet_comm]; exact hv

theorem Reaches.report (h : Reaches w t a b) (hl : Legal q.n t w)
    (hs : s.length = q.n) (hc : Cut a b s) (he : q.X a + q.Y b = q.Z s) :
    s ∈ emit q t w := by
  have hb : base w s = fixed w := by
    rw [fixed,← h.frozenA,← h.frozenB]
    exact (hc.extract w.1 false).union_eq.symm
  have u := (hc.extract w.1 true).extract w.2.1 false
  have v := (hc.extract w.1 true).extract w.2.1 true
  have ha := hc.len.1.trans hs
  have hg := hc.len.2.trans hs
  have hx := extract_sum (hl.length ha)
  have hy := extract_sum (hl.length hg)
  rw [h.suffixA,h.activeA] at hx
  rw [h.suffixB,h.activeB] at hy
  have hm : (extractBits false w.2.1 (free w s)).length = t.m := by
    rw [(extract_size (hl.length hs)).1,hl.innerLen,hl.innerRank]
    have := t.dim; omega
  have hd := (extract_size (hl.length hs)).2.trans hl.innerRank
  apply mem_emit.mpr
  refine ⟨hs,hb,Chart.report (focus q t w) u v hm hd (show _=t.A from Nat.add_right_cancel hx)
    (show _=t.B from Nat.add_right_cancel hy) h.suffixA h.suffixB ?_⟩
  change lift q.n w w.2.2.1 q.X (key w a) + lift q.n w w.2.2.2 q.Y (key w b) =
    lift q.n w (fixed w) q.Z (key w s)
  rw [hl.read _ ha h.frozenA,hl.read _ hg h.frozenB,hl.read _ hs hb,he]

end MSSC.Reserve
