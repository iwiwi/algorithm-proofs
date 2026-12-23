module

public import Convolution.Equality.Trials

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-!
Charge all candidate evaluations. Each prime candidate calls a complete
deterministic modular count, including its own search for phases.
-/

namespace MSSC
variable {A B I J : Type} [Model A] [Model B] {n k r : I → Nat} {x : I → A}
    {q : I → Chart} {u : I → List Cell} {l : I → List Nat}

structure Active (n : I → Nat) (x : I → A) (q : I → Chart) (k : I → Nat)
    (u : I → List Cell) where
  fast : Fast n x u
  valid : ∀ z, (u z).Sublist ((q z).domain (k z))

def Active.pull (h : Active n x q k u) (f : J → I) :
    Active (fun z => n (f z)) (fun z => x (f z)) (fun z => q (f z))
      (fun z => k (f z)) (fun z => u (f z)) :=
  ⟨h.fast.pull f,fun z => h.valid (f z)⟩

def Active.attach (h : Active n x q k u) (y : I → B) :
    Active n (fun z => (x z,y z)) q k u := ⟨h.fast.attach _,h.valid⟩

namespace Provided

theorem legalShort (h : Provided n x q) (hk : Param n x k)
    (hl : ∀ z, (q z).legal (k z) (l z)) (hs : ∀ z, (l z).length ≤ steps) :
    Small n l := by
  apply Small.list ((Poly.const steps).mono hs)
  exact Small.reindex (h.primesShort hk)
    fun z : AtList l => ⟨z.1,z.2.val,hl z.1 _ z.2.property⟩

def trialCost (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hv : Known n x l)
    (hl : ∀ z, (q z).legal (k z) (l z)) (hs : ∀ z, (l z).length ≤ steps) :
    let v := fun z => (q z).trialCost (u z) (l z).prod
    Certified (Work n x v (fun z => SplitPlan.middle (q z).plan)) (Small n v) := by
  let b z := SplitPlan.middle (q z).plan
  let f z := (q z).moment (l z).prod 0 0
  let v z := support ((q z).domain (k z)) (f z)
  have hc : Within n (fun z => (u z).length) b :=
    ((h.domainBase hk).count.trans
      (.by_le fun z => SplitPlan.baseRate_middle (q z).plan)).mono fun z => (hu.valid z).length_le
  have hm := h.plan.midSize
  have ht : Batch n x u b := ⟨hu.fast.work _,hc⟩
  have su : ShortRows n u := Small.reindex (h.validKeys k) fun z : AtList u =>
    ⟨z.1,z.2.val,(hu.valid z.1).subset z.2.property⟩
  have packhf := h.moment hk ok hv hl hs 0 0
  have hf := packhf.1
  have sf := packhf.2
  let X z := (x z,v z)
  have ha := (((Fast.id (n := n) X).snd.member u).read (sf.pull Sigma.fst) (su.arg X)).change
    (v' := fun z => f z.1 z.2.val)
    (fun z => support_on _ ((hu.valid z.1).subset z.2.property))
  have hw := hf.save ((ht.attach v).total (f := f) hm ha)
  have sw := Small.sum (g := f) (Small.ofWithin hc hm) ha.small
  have hi := ((Fast.id _).see sw).toNat.change
    (v' := fun z => (q z).trialCost (u z) (l z).prod)
    (fun z => by simp only [f,← Chart.trial_eq,Int.toNat_natCast])
  exact ⟨hw.finish hi.fast,hi.small⟩

def choosePrime (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hv : Known n x l)
    (hl : ∀ z, (q z).legal (k z) (l z)) (hs : ∀ z, (l z).length < steps) :
    Work n x (fun z => (q z).choosePrime (k z) (u z) (l z).prod)
      (fun z => SplitPlan.chartRate (q z).plan) := by
  let y z := (q z).primesFor (k z)
  let f z p := (q z).trialCost (u z) (p*(l z).prod)
  let b z := SplitPlan.middle (q z).plan
  have hy := h.primesShort hk
  have ht : Active (fun z : AtList y => n z.1) (fun z => (x z.1,z.2.val))
      (fun z => q z.1) (fun z => k z.1) (fun z => u z.1) := (hu.pull Sigma.fst).attach _
  have hc := (hy.arg x).cons (hv.member y)
  have packhf := (h.member y).trialCost (hk.member y) (fun z => ok z.1) ht hc
    (fun z => (hl z.1).of_cons z.2.property) (fun z => hs z.1)
  have hf := packhf.1
  have sf := packhf.2
  simp only [List.prod_cons] at hf sf
  apply (h.primes hk ok).minimize (c := b) (f := f) hy h.rateSize (.nat _ 0) hf sf
  apply (search_within (q := q) (k := k) h.bound.poly
    ok).mono
  intro z
  exact Nat.mul_le_mul_right _ (Chart.pool_le ..)

def filters (h : Provided n x q) (hk : Param n x k) (ok : ∀ z, k z = (q z).plan.k)
    (hu : Active n x q k u) (hr : Param n x r) (hs : ∀ z, r z ≤ steps) :
    Work n x (fun z => (q z).filters (k z) (u z) (r z)) (fun z => SplitPlan.chartRate (q z).plan) := by
  let s z i := (q z).filters (k z) (u z) i
  let y (z : Tick r) := (z.2.val,s z.1 z.2.val)
  let N (z : Tick r) := n z.1
  let X (z : Tick r) := (x z.1,y z)
  apply Work.iterate s hr.fast hr.poly (((Fast.nil _ Nat).work _).change (fun z => (Chart.filters.eq_1 (q z) (k z) (u z)).symm))
  have h' := (h.pull Sigma.fst).attach y
  have hk' := (hk.pull Sigma.fst).attach y
  have hu' := (hu.pull Sigma.fst).attach y
  have hl (z : Tick r) := (q z.1).filters_legal (ok z.1) (u z.1) z.2.val
  have he (z : Tick r) : (s z.1 z.2.val).length < steps := by
    rw [show (s z.1 z.2.val).length = z.2.val from Chart.filters_length ..]
    exact Nat.lt_of_lt_of_le z.2.isLt (hs z.1)
  have sl := h'.legalShort hk' hl (fun z => Nat.le_of_lt (he z))
  have hv := (Fast.id (n := N) X).snd.snd.see sl
  have ht := h'.choosePrime hk' (fun z => ok z.1) hu' hv hl he
  let c (z : Tick r) := (q z.1).choosePrime (k z.1) (u z.1) (s z.1 z.2.val).prod
  have hx := (Fast.id (n := N) (fun z => (X z,c z))).snd.cons (hv.fast.attach c)
  apply ht.save
  apply (hx.work _).change
  intro z
  simp only [X,y,s,c,Chart.filters.eq_2]

end Provided
end MSSC
