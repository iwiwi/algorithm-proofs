module

public import Convolution.Flow.Products

@[expose] public section
set_option autoImplicit false

/-! The streamed coefficients suffice for both the phase search and
the moment calculations. The phase is already in the probe keys. -/

namespace MSSC.Layout
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {a : I → Frame}
    {L : I → Nat} {W : I → Weights} {off : I → Int} {r t : Nat}

def mixtures (h : Layout n x a)
    (hr : Ready n x (fun i => (a i).probe (L i) (W i) r t (off i)))
    (hc : Known n x (fun i => (a i).code)) :
    let p i := (a i).probe (L i) (W i) r t (off i)
    let u i := support (p i).required ((p i).mixture (a i).code [])
    Certified (Act n (fun i => (a i).q.plan.boost) x u (fun i => (a i).q.plan.room))
      (ShortTable n u) := by
  let p i := (a i).probe (L i) (W i) r t (off i)
  let l i := (p i).required
  let y i := group ((p i).stream (a i).code)
  let X i := (x i,y i)
  have hv := hr.shortRequired.arg X
  have hp := (hr.attach y).member l
  have hs := (hp.product ((hc.attach y).member l) (.nil _) hv.fst).fact
  have sw : Small (fun z : AtList l => n z.1) (fun z => (p z.1).mixture (a z.1).code [] z.2.val) := by
    obtain ⟨e,hv⟩ := hs.read (fun z => (z.2.val.2,(p z.1).target [] z.2.val.1 z.2.val.2))
    refine ⟨e,fun z => ?_⟩
    dsimp only
    rw [← Probe.product_eq _ _ _ (List.mem_filter.mp z.2.property).1]
    exact hv z
  have hg := (((Fast.id (n := n) X).snd.member l).get hv).head (.lit _ 0)
  have he := hg.change (fun z => Probe.received (j := p z.1) (c := (a z.1).code)
    (a z.1).len z.2.property)
  refine ⟨(h.samples hr hc).save ?_,.on sw⟩
  exact (((h.data.roomDomain h.k h.ok).attach y).support (v := fun i => (p i).mixture (a i).code []) hr.shortRequired
    h.data.plan.roomSize (fun _ => (nodup_cells ..).filter _) (he.see sw)).act _

end MSSC.Layout
