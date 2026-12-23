module

public import Convolution.Flow.Mixtures
public import Convolution.Flow.Debits

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Stream all nonzero addresses into a common signed dictionary.
Use the same cancellation identity as for the materialized lists. -/

namespace MSSC.Layout
variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {a : I → Frame}
    {L : I → Nat} {W : I → Weights} {off : I → Int} {r t : Nat}

def ledger (h : Layout n x a)
    (hr : Ready n x (fun i => (a i).probe (L i) (W i) r t (off i)))
    (hc : Known n x (fun i => (a i).code))
    (hw : Within n (fun i => ((a i).probe (L i) (W i) r t (off i)).bill (a i).code)
      (fun i => (a i).q.plan.budget)) :
    let p i := (a i).probe (L i) (W i) r t (off i)
    let u i := scatter ((p i).ledger (a i).code)
    Certified (Act n (fun i => (a i).q.plan.boost) x u (fun i => (a i).q.plan.room))
      (ShortTable n u) := by
  let p i := (a i).probe (L i) (W i) r t (off i)
  let l i := others (a i).t
  let f i v := (p i).debits (shift (a i).code v)
  let g i v := (p i).debitBill (shift (a i).code v)
  have hd := (hc.member l).shift ((ShortRows.others h.t.poly).arg x)
  have hf := (hr.member l).flowDebits (t := fun z : AtList l => (a z.1).q.plan) hd
    (fun z => Frame.dim (a z.1) z.2.val) (fun _ => rfl) (fun _ => rfl)
    (fun z => by
      change (a z.1).k-(a z.1).q.plan.x = (a z.1).q.plan.y
      rw [h.ok,← (a z.1).q.plan.inside,Nat.add_sub_cancel_left])
  have hs := ShortRows.flat (n := n) (xs := l) (f := f) ((hr.member l).debits hd).fact
  have ht : Within n (fun i => (p i).ledgerBill (a i).code) (fun i => (a i).q.plan.budget) :=
    hw.mono fun _ => Nat.le_add_left _ _
  have hv := Feeds.flat (xs := l) (s := fun i => (a i).q.plan.room) (f := f)
    (w := g) hr.t.others hf (ht.mono fun _ => Nat.le_add_right _ _)
    (.by_le fun i => Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Frame.addressFit (h.ok i)) (a i).q.plan.k_d))
      (Nat.le_trans (Nat.pow_le_pow_left (by decide) _) (a i).q.plan.partsRoom))
    (ht.mono fun _ => Nat.le_add_left _ _)
  refine ⟨?_, .scatter (Small.ofWithin hv.count h.baseSize) hs⟩
  exact hv.scatter hs h.baseSize (.by_le fun _ => SplitPlan.provision _)
    (fun i => (p i).required) (h.data.roomDomain h.k h.ok).count
    (fun i _ hz => Probe.ledger_key (j := p i) (a i).len hz)

def correct (h : Layout n x a)
    (hr : Ready n x (fun i => (a i).probe (L i) (W i) r t (off i)))
    (hc : Known n x (fun i => (a i).code))
    (hw : Within n (fun i => ((a i).probe (L i) (W i) r t (off i)).bill (a i).code)
      (fun i => (a i).q.plan.budget)) :
    Act n (fun i => (a i).q.plan.boost) x (fun i => ((a i).probe (L i) (W i) r t (off i)).result)
      (fun i => (a i).q.plan.room) := by
  let p i := (a i).probe (L i) (W i) r t (off i)
  let l i := (p i).required
  obtain ⟨hd,sd⟩ := h.mixtures hr hc
  obtain ⟨hb,sb⟩ := h.ledger hr hc hw
  let v i := (support (l i) ((p i).mixture (a i).code []),scatter ((p i).ledger (a i).code))
  have hv := Fast.id (n := n) (fun i => (x i,v i))
  have hz := hr.shortRequired.arg (fun i => (x i,v i))
  have h₁ := (hv.snd.fst.member l).read (sd.pull Sigma.fst) hz
  have h₂ := (hv.snd.snd.member l).read (sb.pull Sigma.fst) hz
  have h₃ : Known (fun z : AtList l => n z.1) (fun z => ((x z.1,v z.1),z.2.val))
      (fun z => (p z.1).wanted z.2.val) := by
    apply (h₁.isub h₂).change
    intro z
    dsimp only [v]
    rw [support_on _ z.2.property]
    exact Probe.cancel (a _).len z.2.property
  exact (hd.both hb).save (((h.data.roomDomain h.k h.ok).attach v).support
    (v := fun i => (p i).wanted) hr.shortRequired h.data.plan.roomSize
    (fun _ => (nodup_cells ..).filter _) h₃ |>.act _)

end MSSC.Layout
