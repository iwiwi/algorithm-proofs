module

public import Convolution.Flow.Trials
public import Convolution.Equality.Search

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Search the prime pool using the streamed zeroth moment. The two
scans multiply the base storage allowance by two factors. -/

namespace MSSC
variable {A B I J : Type} [Model A] [Model B] {n k r : I → Nat} {x : I → A}
    {q : I → Chart} {u : I → List Cell} {l : I → List Nat}


namespace Provided

def flowTrialCost (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hv : Known n x l)
    (hl : ∀ z, (q z).legal (k z) (l z)) (hs : ∀ z, (l z).length ≤ steps) :
    let v := fun z => (q z).trialCost (u z) (l z).prod
    Certified (Act n (fun i => (q i).plan.boost) x v (fun z => SplitPlan.midRoom (q z).plan)) (Small n v) := by
  let b z := SplitPlan.midRoom (q z).plan
  let f z := (q z).moment (l z).prod 0 0
  let v z := support ((q z).domain (k z)) (f z)
  have hc : Within n (fun z => (u z).length) b :=
    ((h.roomDomain hk ok).count.trans
      (.by_le fun z => SplitPlan.firstRoom (q z).plan)).mono fun z => (hu.valid z).length_le
  have hm := h.plan.midRoomSize
  have ht : Batch n x u b := ⟨hu.fast.work _,hc⟩
  have su : ShortRows n u := Small.reindex (h.validKeys k) fun z : AtList u =>
    ⟨z.1,z.2.val,(hu.valid z.1).subset z.2.property⟩
  have packhf := h.flowMoment hk ok hv hl hs 0 0
  have hf := packhf.1
  have sf := packhf.2
  let X z := (x z,v z)
  have ha := (((Fast.id (n := n) X).snd.member u).read (sf.pull Sigma.fst) (su.arg X)).change
    (v' := fun z => f z.1 z.2.val)
    (fun z => support_on _ ((hu.valid z.1).subset z.2.property))
  have hw := hf.saveLocal ((ht.attach v).total (f := f) hm ha)
  have sw := Small.sum (g := f) (Small.ofWithin hc hm) ha.small
  have hi := ((Fast.id _).see sw).toNat.change
    (v' := fun z => (q z).trialCost (u z) (l z).prod)
    (fun z => by simp only [f,← Chart.trial_eq,Int.toNat_natCast])
  exact ⟨hw.finish hi.fast,hi.small⟩

def flowChoosePrime (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hv : Known n x l)
    (hl : ∀ z, (q z).legal (k z) (l z)) (hs : ∀ z, (l z).length < steps) :
    Act n (fun i => (q i).plan.boost) x (fun z => (q z).choosePrime (k z) (u z) (l z).prod)
      (fun z => SplitPlan.endRoom (q z).plan) := by
  let y z := (q z).primesFor (k z)
  let f z p := (q z).trialCost (u z) (p*(l z).prod)
  let b z := SplitPlan.midRoom (q z).plan
  have hy := h.primesShort hk
  have ht : Active (fun z : AtList y => n z.1) (fun z => (x z.1,z.2.val))
      (fun z => q z.1) (fun z => k z.1) (fun z => u z.1) := (hu.pull Sigma.fst).attach _
  have hc := (hy.arg x).cons (hv.member y)
  have packhf := (h.member y).flowTrialCost (hk.member y) (fun z => ok z.1) ht hc
    (fun z => (hl z.1).of_cons z.2.property) (fun z => hs z.1)
  have hf := packhf.1
  have sf := packhf.2
  simp only [List.prod_cons] at hf sf
  apply (h.roomPrimes hk ok).minimizeAct (v := fun z => (q z).plan.boost) (c := b) (f := f) hy h.plan.endRoomSize (.nat _ 0) hf sf
  apply (room_search (q := q) (k := k) h.bound.poly
    ok).mono
  intro z
  exact Nat.mul_le_mul_right _ (Chart.pool_le ..)

def flowFilters (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hr : Param n x r) (hs : ∀ z, r z ≤ steps) :
    Act n (fun i => (q i).plan.boost) x (fun z => (q z).filters (k z) (u z) (r z)) (fun z => SplitPlan.endRoom (q z).plan) := by
  let s z i := (q z).filters (k z) (u z) i
  let y (z : Tick r) := (z.2.val,s z.1 z.2.val)
  let N (z : Tick r) := n z.1
  let X (z : Tick r) := (x z.1,y z)
  apply Act.iterate s hr.fast hr.poly (((Fast.nil _ Nat).act _ _).change (fun z => (Chart.filters.eq_1 (q z) (k z) (u z)).symm))
  have h' := (h.pull Sigma.fst).attach y
  have hk' := (hk.pull Sigma.fst).attach y
  have hu' := (hu.pull Sigma.fst).attach y
  have hl (z : Tick r) := (q z.1).filters_legal (ok z.1) (u z.1) z.2.val
  have he (z : Tick r) : (s z.1 z.2.val).length < steps := by
    rw [show (s z.1 z.2.val).length = z.2.val from Chart.filters_length ..]
    exact Nat.lt_of_lt_of_le z.2.isLt (hs z.1)
  have sl := h'.legalShort hk' hl (fun z => Nat.le_of_lt (he z))
  have hv := (Fast.id (n := N) X).snd.snd.see sl
  have ht := h'.flowChoosePrime hk' (fun z => ok z.1) hu' hv hl he
  let c (z : Tick r) := (q z.1).choosePrime (k z.1) (u z.1) (s z.1 z.2.val).prod
  have hx := (Fast.id (n := N) (fun z => (X z,c z))).snd.cons (hv.fast.attach c)
  apply ht.saveLocal
  apply (hx.work _).change
  intro z
  simp only [X,y,s,c,Chart.filters.eq_2]

end Provided
end MSSC
