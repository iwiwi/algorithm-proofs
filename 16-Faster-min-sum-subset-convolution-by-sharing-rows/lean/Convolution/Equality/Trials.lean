module

public import Convolution.Equality.Moments
public import Convolution.Equality.Claims

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Materialize the six moments and the cache of certified answers. -/

namespace MSSC

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Chart}
    {k : I → Nat} {a : I → List Nat} {r t : Nat}

def Known.energy {z c u v l d h : I → Int}
    (hz : Known n x z) (hc : Known n x c) (hx : Known n x u) (hy : Known n x v)
    (hl : Known n x l) (hd : Known n x d) (hh : Known n x h) :
    Known n x (fun i => MSSC.energy (z i) (c i) (u i) (v i) (l i) (d i) (h i)) :=
  (((hl.iadd hh).iadd ((Known.int _ 2).imul hd)).isub
    (((Known.int _ 2).imul hz).imul (hx.iadd hy))).iadd ((hz.imul hz).imul hc)

def Known.output {z : I → Cell} (h : Known n x z) :
    Known n x (fun i => (z i).output) := (h.fst.fst.cup h.fst.snd).append h.snd

def Chart.sums (q : Chart) (k : Nat) (a : List Nat) (r t : Nat) := support (q.domain k) (q.moment a.prod r t)

def get_moment (h : Fast n x (fun i => (q i).sums (k i) (a i) r t))
    (hs : ShortTable n (fun i => (q i).sums (k i) (a i) r t))
    (hl : ShortRows n (fun i => (q i).domain (k i))) :
    Known (fun z : AtList (fun i => (q i).domain (k i)) => n z.1)
      (fun z => (x z.1,z.2.val)) (fun z => (q z.1).moment (a z.1).prod r t z.2.val) := by
  apply ((h.member _).read (hs.pull Sigma.fst) (hl.arg x)).change
  exact fun z => support_on _ z.2.property

def Provided.claims (h : Provided n x q) (hk : Param n x k) (ha : Known n x a)
    (ok : ∀ i, k i = (q i).plan.k)
    (valid : ∀ i, (q i).legal (k i) (a i) ∧ (a i).length ≤ steps) :
    Batch n x (fun i => (q i).claims (k i) (a i)) (fun i => SplitPlan.chartRate (q i).plan) := by
  let l i := (q i).domain (k i)
  let f i := (q i).sums (k i) (a i)
  let v i := (f i 0 0,f i 1 0,f i 0 1,f i 2 0,f i 1 1,f i 0 2)
  obtain ⟨hc,sc⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 0 0
  obtain ⟨hx,sx⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 1 0
  obtain ⟨hy,sy⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 0 1
  obtain ⟨hl,sl⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 2 0
  obtain ⟨hd,sd⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 1 1
  obtain ⟨hr,sr⟩ := h.moment hk ok ha (fun i => (valid i).1) (fun i => (valid i).2) 0 2
  have hv : Work n x v (fun i => SplitPlan.chartRate (q i).plan) :=
    (hc.both (hx.both (hy.both (hl.both (hd.both hr))))).weaken
      fun i => SplitPlan.middle_le (q i).plan
  let X i := (x i,v i)
  have hV := (Fast.id (n := n) X).snd
  have ks := h.validKeys k
  have hz := ks.arg X
  have hc' := get_moment (q := q) (k := k) (a := a) (r := 0) (t := 0) hV.fst sc ks
  have hx' := get_moment (q := q) (k := k) (a := a) (r := 1) (t := 0) hV.snd.fst sx ks
  have hy' := get_moment (q := q) (k := k) (a := a) (r := 0) (t := 1) hV.snd.snd.fst sy ks
  have hl' := get_moment (q := q) (k := k) (a := a) (r := 2) (t := 0) hV.snd.snd.snd.fst sl ks
  have hd' := get_moment (q := q) (k := k) (a := a) (r := 1) (t := 1)
    hV.snd.snd.snd.snd.fst sd ks
  have hr' := get_moment (q := q) (k := k) (a := a) (r := 0) (t := 2)
    hV.snd.snd.snd.snd.snd sr ks
  have target := ((h.Z.attach v).member l).read hz.output
  have cert := target.energy hc' hx' hy' hl' hd' hr'
  have accept := (cert.eq (.int _ 0)).choose
    ((hz.fast.pair hc'.fast).cons (.nil _ _)) (Fast.nil _ _)
  apply Batch.bind hv.keep
  have hlst := (h.domain hk).attach v
  apply hlst.flat (f := fun i => (q i).claim (a i)) (w := fun _ _ => 1)
  · refine ⟨accept.change ?_,.by_le ?_⟩
    · intro z; simp [Chart.claim,Chart.certificate,Chart.target]; rfl
    · intro z; unfold Chart.claim; split <;> simp
  · simpa only [mass_const,Nat.mul_one] using hlst.count

def Provided.responses (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ i, k i = (q i).plan.k) {v : I → List (List Nat)} (hv : Known n x v)
    (valid : ∀ i, (q i).valid (k i) (v i)) :
    Work n x (fun i => (q i).cache (k i) (v i)) (fun i => SplitPlan.chartRate (q i).plan) := by
  have hf := (h.member v).claims (hk.member v) (ShortRows.arg hv.small.items x) (fun z => ok z.1)
    (fun z => valid z.1 _ z.2.property)
  have hl := (Batch.fast hv.fast).grow (b := fun i => SplitPlan.chartRate (q i).plan) (hv.small.length.within _)
  have hr := hl.flatPoly (f := fun i => (q i).claims (k i)) hv.small.length hf
  apply hr.group
  obtain ⟨e,he⟩ := h.validKeys k
  refine ⟨e, fun ⟨i,⟨z,c⟩,hz⟩ => ?_⟩
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hz
  exact he ⟨i,z,(Chart.claim_iff.mp hu).1⟩

end MSSC
