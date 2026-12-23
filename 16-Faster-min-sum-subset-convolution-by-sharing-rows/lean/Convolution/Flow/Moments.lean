module

public import Convolution.Flow.Weights
public import Convolution.Equality.Moments

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The two offsets for a moment each pay for phase selection, product
extraction, the entire address loop and exact cancellation. -/

namespace MSSC
variable {I A : Type} [Model A] {n k : I → Nat} {x : I → A} {a : I → Frame}
    {l : I → List Nat} {off : I → Int} {q : I → Chart}

namespace Layout

def flowClean (h : Layout n x a) (hv : Known n x l)
    (hl : ∀ z, (a z).q.legal (a z).k (l z)) (he : ∀ z, (l z).length = (a z).i)
    (r t : Nat) (ho : Known n x off) (hf : ∀ z, off z = 0 ∨ off z = -((l z).prod:Int)) :
    let y := fun z =>
      ((a z).probe (l z).prod ((a z).weigh (l z)) r t (off z)).result
    Certified (Act n (fun i => (a i).q.plan.boost) x y (fun z => SplitPlan.midRoom (a z).q.plan)) (ShortTable n y) := by
  let y z := (a z).weigh (l z)
  have hi := fun z => Nat.le_of_eq (he z)
  have hw := h.flowWeigh hv hl hi
  have sw := h.shortWeights hl hi
  obtain ⟨hb,hr,hc⟩ := (h.attach y).roomPrepare (hv.prod.attach y)
    ((Fast.id _).snd.see sw) (fun z => (hl z).pos) r t (ho.attach y)
  have hn := ((h.attach y).attach _).correct hr hc (h.full hl he r t hf)
  exact ⟨hw.save ((hb.saveAct hn).weaken
    fun _ => SplitPlan.firstRoom ..),hr.shortResult⟩

def flowMoment (h : Layout n x a) (hv : Known n x l)
    (hl : ∀ z, (a z).q.legal (a z).k (l z)) (he : ∀ z, (l z).length = (a z).i)
    (r t : Nat) :
    let y := fun z => support ((a z).q.domain (a z).k) ((a z).q.moment (l z).prod r t)
    Certified (Act n (fun i => (a i).q.plan.boost) x y (fun z => SplitPlan.midRoom (a z).q.plan)) (ShortTable n y) := by
  let u z := (a z).q.domain (a z).k
  let v z e := ((a z).probe (l z).prod ((a z).weigh (l z)) r t e).result
  let out z := (v z 0,v z (-((l z).prod:Int)))
  have hm := ((Known.int _ 0).isub hv.prod.cast).change
    (v' := fun z => -((l z).prod : Int)) (fun _ => Int.zero_sub _)
  have packh₀ := h.flowClean hv hl he r t (.int _ 0) (fun _ => .inl rfl)
  have h₀ := packh₀.1
  have s₀ := packh₀.2
  have packh₁ := h.flowClean hv hl he r t hm (fun _ => .inr rfl)
  have h₁ := packh₁.1
  have s₁ := packh₁.2
  have hp := (Fast.id (n := n) (fun z => (x z,out z))).snd.member u
  have hs := h.data.validKeys (fun z => (a z).k)
  have z := hs.arg (fun i => (x i,out i))
  have hw : ∀ z, (a z).amplitude (l z).prod ((a z).weigh (l z)) :=
    fun z => ⟨Frame.room (h.many z) (hl z) (Nat.le_of_eq (he z)),Frame.weigh_length ..⟩
  have hval := ((hp.fst.read (s₀.pull Sigma.fst) z).iadd (hp.snd.read (s₁.pull Sigma.fst) z)).change
    (fun p => Frame.probe_pair (hw p.1) r t p.2.property)
  exact ⟨(h₀.both h₁).saveLocal (((((h.data.roomDomain h.k h.ok).attach out).support hs h.data.plan.roomSize
    (fun _ => (nodup_cells ..).filter _) hval)).weaken fun _ => SplitPlan.firstRoom ..),.on hval.small⟩

end Layout

def Provided.flowMoment (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hv : Known n x l)
    (hl : ∀ z, (q z).legal (k z) (l z)) (he : ∀ z, (l z).length ≤ steps)
    (r t : Nat) :
    let y := fun z => support ((q z).domain (k z)) ((q z).moment (l z).prod r t)
    Certified (Act n (fun i => (q i).plan.boost) x y (fun z => SplitPlan.midRoom (q z).plan)) (ShortTable n y) :=
  Layout.flowMoment (a := fun z => ⟨q z,k z,(l z).length⟩)
    ⟨h,hk,⟨hv.length.fast,hv.small.length⟩,ok,he⟩ hv hl (fun _ => rfl) r t

end MSSC
