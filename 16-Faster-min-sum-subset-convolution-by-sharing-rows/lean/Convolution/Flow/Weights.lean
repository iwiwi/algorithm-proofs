module

public import Convolution.Flow.Tables

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The phase search uses only the short coefficient lists. Each candidate
runs the complete streamed computation, with its own charge. -/

namespace MSSC
namespace Layout

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {a : I → Frame}
    {L p : I → Nat} {W : I → Weights} {l : I → List Nat} {off : I → Int}

def flowWeightSum (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (pos : ∀ z, 0 < L z) (hf : Known n x off) :
    Certified (Act n (fun i => (a i).q.plan.boost) x (fun z => (a z).weightSum (L z) (W z) (off z)) (fun z => SplitPlan.room (a z).q.plan))
      (Small n (fun z => (a z).weightSum (L z) (W z) (off z))) := by
  obtain ⟨hv,hr,hc⟩ := h.roomPrepare hl hw pos 0 0 hf
  have packhe := (h.attach _).mixtures hr hc
  have he := packhe.1
  have se := packhe.2
  let v z := (a z).pack (L z) (W z) 0 0
  let u z := (a z).q.domain (a z).k
  let f z := ((a z).probe (L z) (W z) 0 0 (off z)).mixture (a z).code []
  let y z := support (u z) (f z)
  let X z := (x z,y z)
  have ht := (h.data.validKeys (fun z => (a z).k)).arg X
  have hz := (((Fast.id (n := n) X).snd.member u).read (se.pull Sigma.fst) ht).change
    (v' := fun p => f p.1 p.2.val) (fun p => support_on _ p.2.property)
  exact ⟨(hv.saveAct he).saveLocal
    (((h.data.roomDomain h.k h.ok).attach y).total (f := f) h.data.plan.roomSize hz),
    Small.sum (g := f) (Small.ofWithin (h.data.roomDomain h.k h.ok).count h.data.plan.roomSize) hz.small⟩

def flowScore (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (fit : ∀ z, (a z).amplitude (L z) (W z)) :
    Certified (Act n (fun i => (a i).q.plan.boost) x (fun z => (a z).score (L z) (W z)) (fun z => SplitPlan.room (a z).q.plan))
      (Small n (fun z => (a z).score (L z) (W z))) := by
  have hp := fun z => (fit z).1.1
  have hm := ((Known.int _ 0).isub hl.cast).change
    (v' := fun z => -(L z : Int)) (fun _ => Int.zero_sub _)
  have packh₀ := h.flowWeightSum hl hw hp (.int _ 0)
  have h₀ := packh₀.1
  have s₀ := packh₀.2
  have packh₁ := h.flowWeightSum hl hw hp hm
  have h₁ := packh₁.1
  have s₁ := packh₁.2
  let v z := ((a z).weightSum (L z) (W z) 0,(a z).weightSum (L z) (W z) (-(L z:Int)))
  have hv := (Fast.id (n := n) v).see (s₀.pair s₁)
  have hs := (hv.fst.iadd hv.snd).toNat.change (v' := fun z => (a z).score (L z) (W z))
    (fun z => by simp only [v,← Frame.score_eq (fit z),Int.toNat_natCast])
  exact ⟨(h₀.both h₁).finish hs.fast,hs.small⟩

def flowUpdate (h : Layout n x a) (hl : Known n x L) (hw : Known n x W) (hp : Known n x p)
    (pa : ∀ z, p z ∈ (a z).q.primesFor (a z).k)
    (fit : ∀ z, (a z).amplitude (L z * p z) (W z)) :
    Act n (fun i => (a i).q.plan.boost) x (fun z => (a z).update (L z) (W z) (p z))
      (fun z => SplitPlan.midRoom (a z).q.plan) := by
  let u z := List.range (p z)
  let f z t := (a z).score (L z * p z) (bump (W z) (L z) t)
  have hu := ShortRows.range hp.small
  have hb := (hw.member u).bump (hl.member u) (hu.arg x)
  have packhs := (h.member u).flowScore ((hl.mul hp).member u) hb
    (fun z => ⟨(fit z.1).1,(bump_length ..).trans (fit z.1).2⟩)
  have hs := packhs.1
  have ss := packhs.2
  have hv : Within n (fun z => (u z).length * SplitPlan.room (a z).q.plan)
      (fun z => SplitPlan.midRoom (a z).q.plan) := by
    apply (room_within (q := fun z => (a z).q) h.data.bound.poly h.ok).mono
    intro z
    rw [show (u z).length = p z from List.length_range]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Chart.prime_limits (pa z)).2.2)
  have ht : Within n p (fun z => SplitPlan.midRoom (a z).q.plan) := by
    apply hv.mono
    intro z
    rw [show (u z).length = p z from List.length_range]
    exact Nat.le_mul_of_pos_right _ (SplitPlan.roomPos _)
  have he := ((Batch.range hp).grow ht).minimizeAct (v := fun z => (a z).q.plan.boost) (c := fun z => SplitPlan.room (a z).q.plan)
    (f := f) hu h.data.plan.midRoomSize (.nat _ 0) hs ss hv
  let y z := (a z).pick (L z) (W z) (p z)
  have sy : Small n y := hp.small.le fun z =>
    Nat.le_of_lt (Frame.pick_lt _ _ _ (Chart.prime_limits (pa z)).1.pos)
  exact he.saveLocal (((hw.attach y).bump (hl.attach y) ((Fast.id _).snd.see sy)).fast.work _)

def flowWeigh (h : Layout n x a) (hv : Known n x l)
    (hl : ∀ z, (a z).q.legal (a z).k (l z)) (he : ∀ z, (l z).length ≤ (a z).i) :
    Act n (fun i => (a i).q.plan.boost) x (fun z => (a z).weigh (l z)) (fun z => SplitPlan.midRoom (a z).q.plan) := by
  let s z r := (a z).weigh r
  apply Act.back s hv (((h.m.replicate (.nat _ 0)).fast.act _ _).change
    (fun z => (Frame.weigh.eq_1 _).symm))
  obtain ⟨ht,hp⟩ := hv.back s
  let y (z : Back l) := (z.2.val,s z.1 (tailAt l z))
  have hh := (h.pull (fun z : Back l => z.1)).attach y
  have hy := fun z : Back l => Back.legal z (hl z.1)
  have hy' := fun z : Back l => Nat.lt_of_lt_of_le (Back.size z) (he z.1)
  have sw := hh.shortWeights (l := tailAt l) (fun z => (hy z).1)
    (fun z => Nat.le_of_lt (hy' z))
  have hm (z : Back l) : (a z.1).fits ((tailAt l z).prod * factorAt l z) := by
    have hx := (hy z).1.of_cons (hy z).2
    have hg : (factorAt l z :: tailAt l z).length ≤ (a z.1).i := hy' z
    have H := Frame.room (a := a z.1) (h.many z.1) hx hg
    rwa [List.prod_cons,Nat.mul_comm] at H
  exact hh.flowUpdate ht.prod ((Fast.id _).snd.snd.see sw) hp (fun z => (hy z).2)
    (fun z => ⟨hm z,Frame.weigh_length ..⟩)

end Layout
end MSSC
