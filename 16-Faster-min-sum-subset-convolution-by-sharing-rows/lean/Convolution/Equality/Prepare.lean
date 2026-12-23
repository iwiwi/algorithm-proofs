module

public import Convolution.Equality.Data

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-!
Materialize the three keyed arrays, the two coefficient arrays and
the code. The score for phase selection uses dense products alone.
-/

namespace MSSC

def Frame.pack (a : Frame) (L : Nat) (W : Weights) (r t : Nat) :=
  (a.code,keyed a.q.n L W a.q.X,keyed a.q.n L W a.q.Y,keyed a.q.n L W a.q.Z,
    powerTable a.q.n r a.q.X,powerTable a.q.n t a.q.Y)

namespace Layout

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A} {a : I → Frame}
    {L p : I → Nat} {W : I → Weights} {l : I → List Nat} {off : I → Int}

def prepare (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (pos : ∀ z, 0 < L z) (r t : Nat) (hf : Known n x off) :
    let v := fun z => (a z).pack (L z) (W z) r t
    Work n x v (fun z => SplitPlan.budget (a z).q.plan) ×
    Ready n (fun z => (x z,v z)) (fun z => (a z).probe (L z) (W z) r t (off z)) ×
    Known n (fun z => (x z,v z)) (fun z => (a z).code) := by
  obtain ⟨a₁,s₁⟩ := h.data.X.keyed h.data.plan hl hw pos
  obtain ⟨a₂,s₂⟩ := h.data.Y.keyed h.data.plan hl hw pos
  obtain ⟨a₃,s₃⟩ := h.data.Z.keyed h.data.plan hl hw pos
  obtain ⟨a₄,s₄⟩ := h.data.X.powerTable h.data.plan r
  obtain ⟨a₅,s₅⟩ := h.data.Y.powerTable h.data.plan t
  let v := fun z => (a z).pack (L z) (W z) r t
  have hy := (Fast.id (n := n) (fun z => (x z,v z))).snd
  have hg := hy.snd
  exact ⟨h.code.both (a₁.both (a₂.both (a₃.both (a₄.both a₅)))),
    ⟨h.m.attach _,h.data.plan.left.attach _,h.data.plan.right.attach _,h.data.plan.xRank.attach _,
      h.suffix.attach _,h.k.attach _,h.t.attach _,h.width.attach _,
      ⟨hg.fst,s₁⟩,⟨hg.snd.fst,s₂⟩,⟨hg.snd.snd.fst,s₃⟩,⟨hg.snd.snd.snd.fst,s₄⟩,
      ⟨hg.snd.snd.snd.snd,s₅⟩,hf.attach _⟩,hy.fst.see (.matrix h.m.poly h.t.poly)⟩

def weightSum (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (pos : ∀ z, 0 < L z) (hf : Known n x off) :
    Certified (Work n x (fun z => (a z).weightSum (L z) (W z) (off z)) (fun z => SplitPlan.budget (a z).q.plan))
      (Small n (fun z => (a z).weightSum (L z) (W z) (off z))) := by
  obtain ⟨hv,hr,hc⟩ := h.prepare hl hw pos 0 0 hf
  have packhe := hr.mixtures hc (.nil _) (fun z => (a z).len) h.valid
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
  exact ⟨(hv.save (he.budget (h.dense L W 0 0 off))).save
    (((h.data.domainBase h.k).attach y).total (f := f) h.baseSize hz),
    Small.sum (g := f) (Small.ofWithin (h.data.domainBase h.k).count h.baseSize) hz.small⟩

def score (h : Layout n x a) (hl : Known n x L) (hw : Known n x W)
    (fit : ∀ z, (a z).amplitude (L z) (W z)) :
    Certified (Work n x (fun z => (a z).score (L z) (W z)) (fun z => SplitPlan.budget (a z).q.plan))
      (Small n (fun z => (a z).score (L z) (W z))) := by
  have hp := fun z => (fit z).1.1
  have hm := ((Known.int _ 0).isub hl.cast).change
    (v' := fun z => -(L z : Int)) (fun _ => Int.zero_sub _)
  have packh₀ := h.weightSum hl hw hp (.int _ 0)
  have h₀ := packh₀.1
  have s₀ := packh₀.2
  have packh₁ := h.weightSum hl hw hp hm
  have h₁ := packh₁.1
  have s₁ := packh₁.2
  let v z := ((a z).weightSum (L z) (W z) 0,(a z).weightSum (L z) (W z) (-(L z:Int)))
  have hv := (Fast.id (n := n) v).see (s₀.pair s₁)
  have hs := (hv.fst.iadd hv.snd).toNat.change (v' := fun z => (a z).score (L z) (W z))
    (fun z => by simp only [v,← Frame.score_eq (fit z),Int.toNat_natCast])
  exact ⟨(h₀.both h₁).finish hs.fast,hs.small⟩

def update (h : Layout n x a) (hl : Known n x L) (hw : Known n x W) (hp : Known n x p)
    (pa : ∀ z, p z ∈ (a z).q.primesFor (a z).k)
    (fit : ∀ z, (a z).amplitude (L z * p z) (W z)) :
    Work n x (fun z => (a z).update (L z) (W z) (p z))
      (fun z => SplitPlan.middle (a z).q.plan) := by
  let u z := List.range (p z)
  let f z t := (a z).score (L z * p z) (bump (W z) (L z) t)
  have hu := ShortRows.range hp.small
  have hb := (hw.member u).bump (hl.member u) (hu.arg x)
  have packhs := (h.member u).score ((hl.mul hp).member u) hb
    (fun z => ⟨(fit z.1).1,(bump_length ..).trans (fit z.1).2⟩)
  have hs := packhs.1
  have ss := packhs.2
  have hv : Within n (fun z => (u z).length * SplitPlan.budget (a z).q.plan)
      (fun z => SplitPlan.middle (a z).q.plan) := by
    apply (middle_within (q := fun z => (a z).q) h.data.bound.poly h.ok).mono
    intro z
    rw [show (u z).length = p z from List.length_range]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Chart.prime_limits (pa z)).2.2)
  have ht : Within n p (fun z => SplitPlan.middle (a z).q.plan) := by
    apply hv.mono
    intro z
    rw [show (u z).length = p z from List.length_range]
    exact Nat.le_mul_of_pos_right _ (SplitPlan.base_pos _)
  have he := ((Batch.range hp).grow ht).minimize (c := fun z => SplitPlan.budget (a z).q.plan)
    (f := f) hu h.midSize (.nat _ 0) hs ss hv
  let y z := (a z).pick (L z) (W z) (p z)
  have sy : Small n y := hp.small.le fun z =>
    Nat.le_of_lt (Frame.pick_lt _ _ _ (Chart.prime_limits (pa z)).1.pos)
  exact he.save (((hw.attach y).bump (hl.attach y) ((Fast.id _).snd.see sy)).fast.work _)

def weigh (h : Layout n x a) (hv : Known n x l)
    (hl : ∀ z, (a z).q.legal (a z).k (l z)) (he : ∀ z, (l z).length ≤ (a z).i) :
    Work n x (fun z => (a z).weigh (l z)) (fun z => SplitPlan.middle (a z).q.plan) := by
  let s z r := (a z).weigh r
  apply Work.back s hv (((h.m.replicate (.nat _ 0)).fast.work _).change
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
  exact hh.update ht.prod ((Fast.id _).snd.snd.see sw) hp (fun z => (hy z).2)
    (fun z => ⟨hm z,Frame.weigh_length ..⟩)

end Layout
end MSSC
