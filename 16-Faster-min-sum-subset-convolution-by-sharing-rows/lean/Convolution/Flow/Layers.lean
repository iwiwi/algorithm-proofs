module

public import Convolution.Flow.Search
public import Convolution.Equality.Layers

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The full adaptive schedule for one fixed split. Results are the same
mathematical tables as in the unrestricted-space implementation. -/

namespace MSSC
variable {A I : Type} [Model A] {n k r : I → Nat} {x : I → A}
    {q : I → Chart} {v : I → List (List Nat)}

def Provided.flowPending (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hv : Known n x v)
    (valid : ∀ z, (q z).valid (k z) (v z)) :
    Act n (fun i => (q i).plan.boost) x (fun z => (q z).pending (k z) (v z)) (fun z => SplitPlan.endRoom (q z).plan) := by
  let l z := (q z).domain (k z)
  let c z := (q z).cache (k z) (v z)
  have hc := h.flowResponses hk ok hv valid
  have hy := (h.validKeys k).arg (fun z => (x z,c z))
  have ha := ((Fast.id (n := n) (fun z => (x z,c z))).snd.member l).get hy
  exact hc.saveLocal (((h.endDomain hk ok).attach c).filter (f := fun z a => (c z a).isEmpty) ha.empty).code

def Provided.flowExtendHistory (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hv : Known n x v)
    (valid : ∀ z, (q z).valid (k z) (v z)) :
    Act n (fun i => (q i).plan.boost) x (fun z => (q z).filters (k z) ((q z).pending (k z) (v z)) steps :: v z)
      (fun z => SplitPlan.endRoom (q z).plan) := by
  let u z := (q z).pending (k z) (v z)
  have ha : Active n (fun z => (x z,u z)) q k u := ⟨(Fast.id _).snd,fun _ =>
    List.filter_sublist⟩
  have hf := (h.attach u).flowFilters (hk.attach u) ok ha (.const _ steps) (fun _ => Nat.le_refl _)
  have hu := h.flowPending hk ok hv valid
  exact (hu.save hf).saveLocal (((Fast.id _).snd.cons (hv.fast.attach _)).work _)

def Provided.flowHistory (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ z, k z = (q z).plan.k) (hr : Param n x r) :
    Act n (fun i => (q i).plan.boost) x (fun z => (q z).history (k z) (r z)) (fun z => SplitPlan.endRoom (q z).plan) := by
  let s z i := (q z).history (k z) i
  let y (z : Tick r) := (z.2.val,s z.1 z.2.val)
  let N (z : Tick r) := n z.1
  let X (z : Tick r) := (x z.1,y z)
  apply Act.iterate s hr.fast hr.poly (((Fast.nil _ (List Nat)).act _ _).change
    (fun z => (Chart.history.eq_1 (q z) (k z)).symm))
  have h' := (h.pull Sigma.fst).attach y
  have hk' := (hk.pull Sigma.fst).attach y
  have sv := h'.shortHistory hk' (fun z => ok z.1) hr.poly.tick
  have hv := (Fast.id (n := N) X).snd.snd.see sv
  apply (h'.flowExtendHistory hk' (fun z => ok z.1) hv
    (fun z => (q z.1).history_valid (ok z.1) z.2.val)).change
  intro z
  simp only [X,y,s,Chart.history.eq_2]

def Provided.flowFinishLayer (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ i, k i = (q i).plan.k) :
    Act n (fun i => (q i).plan.boost) x (fun i => (q i).cache (k i) ((q i).history (k i) (q i).rounds))
      (fun i => SplitPlan.endRoom (q i).plan) := by
  let v i := (q i).history (k i) (q i).rounds
  have hr : Param n x (fun i => (q i).rounds) :=
    ((Param.const _ 2).mul h.N).add (.const _ 1)
  have hv := h.flowHistory hk ok hr
  have sv := h.shortHistory hk ok hr.poly
  exact hv.save ((h.attach v).flowResponses (hk.attach v) ok ((Fast.id _).snd.see sv)
    (fun z => (q z).history_valid (ok z) _))

/-- Deterministic computation of all exact counts in one layer. -/
def Provided.flowRecords (h : Provided n x q) (hk : Param n x k)
    (hq : ∀ i, (q i).bounded) (ok : ∀ i, k i = (q i).plan.k) :
    ScheduledList n (fun i => (q i).plan.boost) x (fun i => (q i).records (k i)) (fun i => SplitPlan.endRoom (q i).plan) := by
  let u i := (q i).domain (k i)
  let c i := (q i).cache (k i) ((q i).history (k i) (q i).rounds)
  let X i := (x i,c i)
  have hz := (h.validKeys k).arg X
  have he := (((Fast.id (n := n) X).snd.member u).get hz).head (.lit _ 0)
  have ht := he.change (fun z => Chart.recovered (hq z.1) (ok z.1) z.2.property)
  exact ScheduledList.bind (h.flowFinishLayer hk ok).keep
    (((h.endDomain hk ok).attach c).map (f := fun i (z : Cell) => (z.output,(q i).count z))
      (hz.output.fast.pair ht))

def Provided.flowReadout (h : Provided n x q) (hq : ∀ i, (q i).bounded) :
    let f i := scatter ((q i).records (q i).plan.k)
    Certified (Act n (fun i => (q i).plan.boost) x f (fun i => SplitPlan.endRoom (q i).plan)) (ShortTable n f) :=
  (h.flowRecords h.plan.k hq (fun _ => rfl)).scatterPair (h.records_short _) h.plan.endRoomSize

end MSSC
