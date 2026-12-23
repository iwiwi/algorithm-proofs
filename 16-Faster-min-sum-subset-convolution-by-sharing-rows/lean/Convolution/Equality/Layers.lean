module

public import Convolution.Equality.Search

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-!
Run a polynomial number of adaptive batches. Only the lists of primes
need to be carried as state. Rebuilding the cache by executing all
earlier filters is explicitly charged.
-/

namespace MSSC

variable {A I : Type} [Model A] {n k r : I → Nat} {x : I → A}
    {q : I → Chart} {v : I → List (List Nat)}

def Provided.pending (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hv : Known n x v)
    (valid : ∀ z, (q z).valid (k z) (v z)) :
    Work n x (fun z => (q z).pending (k z) (v z)) (fun z => SplitPlan.chartRate (q z).plan) := by
  let l z := (q z).domain (k z)
  let c z := (q z).cache (k z) (v z)
  have hc := h.responses hk ok hv valid
  have hy := (h.validKeys k).arg (fun z => (x z,c z))
  have ha := ((Fast.id (n := n) (fun z => (x z,c z))).snd.member l).get hy
  exact hc.save (((h.domain hk).attach c).filter (f := fun z a => (c z a).isEmpty) ha.empty).code

def Provided.extendHistory (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hv : Known n x v)
    (valid : ∀ z, (q z).valid (k z) (v z)) :
    Work n x (fun z => (q z).filters (k z) ((q z).pending (k z) (v z)) steps :: v z)
      (fun z => SplitPlan.chartRate (q z).plan) := by
  let u z := (q z).pending (k z) (v z)
  have ha : Active n (fun z => (x z,u z)) q k u := ⟨(Fast.id _).snd,fun _ =>
    List.filter_sublist⟩
  have hf := (h.attach u).filters (hk.attach u) ok ha (.const _ steps) (fun _ => Nat.le_refl _)
  have hu := h.pending hk ok hv valid
  exact (hu.save hf).save (((Fast.id _).snd.cons (hv.fast.attach _)).work _)

theorem Provided.shortHistory (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hr : Poly n r) :
    Small n (fun z => (q z).history (k z) (r z)) := by
  let v z := (q z).history (k z) (r z)
  apply Small.list (by simpa only [Chart.history_length] using hr)
  have hv (z : AtList v) :=
    Chart.history_valid (q z.1) (ok z.1) (r z.1) _ z.2.property
  exact (h.member v).legalShort (hk.member v) (fun z => (hv z).1) (fun z => (hv z).2)

def Provided.history (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hr : Param n x r) :
    Work n x (fun z => (q z).history (k z) (r z)) (fun z => SplitPlan.chartRate (q z).plan) := by
  let s z i := (q z).history (k z) i
  let y (z : Tick r) := (z.2.val,s z.1 z.2.val)
  let N (z : Tick r) := n z.1
  let X (z : Tick r) := (x z.1,y z)
  apply Work.iterate s hr.fast hr.poly (((Fast.nil _ (List Nat)).work _).change
    (fun z => (Chart.history.eq_1 (q z) (k z)).symm))
  have h' := (h.pull Sigma.fst).attach y
  have hk' := (hk.pull Sigma.fst).attach y
  have sv := h'.shortHistory hk' (fun z => ok z.1) hr.poly.tick
  have hv := (Fast.id (n := N) X).snd.snd.see sv
  apply (h'.extendHistory hk' (fun z => ok z.1) hv
    (fun z => (q z.1).history_valid (ok z.1) z.2.val)).change
  intro z
  simp only [X,y,s,Chart.history.eq_2]

def Chart.records (q : Chart) (k : Nat) :=
  (q.domain k).map fun z => (z.output,q.count z)

theorem Chart.count_le (q : Chart) (z : Cell) : (q.count z).natAbs ≤ 2^pop z.2 := by
  apply Nat.le_trans (abs_sum (b := 1) ?_) (by rw [Nat.mul_one,cuts_card]; exact binom_le ..)
  intro u _
  split <;> decide

theorem Provided.records_short (h : Provided n x q) (k : I → Nat) :
    ShortRows n (fun i => (q i).records (k i)) := by
  have hz := (h.validKeys k).arg x
  apply ShortRows.image
  exact hz.output.small.pair (Small.int ((Small.pow2 (hz.snd.small.length.mono
    fun _ => pop_le _)).le fun _ => Chart.count_le ..))

def Provided.finishLayer (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ i, k i = (q i).plan.k) :
    Work n x (fun i => (q i).cache (k i) ((q i).history (k i) (q i).rounds))
      (fun i => SplitPlan.chartRate (q i).plan) := by
  let v i := (q i).history (k i) (q i).rounds
  have hr : Param n x (fun i => (q i).rounds) :=
    ((Param.const _ 2).mul h.N).add (.const _ 1)
  have hv := h.history hk ok hr
  have sv := h.shortHistory hk ok hr.poly
  exact hv.save ((h.attach v).responses (hk.attach v) ok ((Fast.id _).snd.see sv)
    (fun z => (q z).history_valid (ok z) _))

/-- Deterministic computation of all exact counts in one layer. -/
def Provided.records (h : Provided n x q) (hk : Param n x k)
    (hq : ∀ i, (q i).bounded) (ok : ∀ i, k i = (q i).plan.k) :
    Batch n x (fun i => (q i).records (k i)) (fun i => SplitPlan.chartRate (q i).plan) := by
  let u i := (q i).domain (k i)
  let c i := (q i).cache (k i) ((q i).history (k i) (q i).rounds)
  let X i := (x i,c i)
  have hz := (h.validKeys k).arg X
  have he := (((Fast.id (n := n) X).snd.member u).get hz).head (.lit _ 0)
  have ht := he.change (fun z => Chart.recovered (hq z.1) (ok z.1) z.2.property)
  exact Batch.bind (h.finishLayer hk ok).keep
    (((h.domain hk).attach c).map (f := fun i (z : Cell) => (z.output,(q i).count z))
      (hz.output.fast.pair ht))

def Provided.readout (h : Provided n x q) (hq : ∀ i, (q i).bounded) :
    let f i := scatter ((q i).records (q i).plan.k)
    Certified (Work n x f (fun i => SplitPlan.chartRate (q i).plan)) (ShortTable n f) :=
  (h.records h.plan.k hq (fun _ => rfl)).scatterPair (h.records_short _) h.rateSize

end MSSC
