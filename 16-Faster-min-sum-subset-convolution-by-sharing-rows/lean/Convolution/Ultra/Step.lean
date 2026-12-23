module

public import Convolution.Ultra.FullRow

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A digit costs at most a table sweep plus one direct scan per
discarded cut. The second term pays for a fallback only on failure. -/

namespace MSSC.Ultra

open Heavy Wide

def bill (q : Digit) (r : Rows) := 2^q.n*q.w + q.discard r*(3^q.n*q.w)

abbrev slow {I : Type} (q : I → Digit) := fun i => 3^(q i).n*(q i).w
abbrev payment {I : Type} (q : I → Digit) (r : I → Rows) := fun i => bill (q i) (r i)

namespace Source

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def block (h : Source n x q r) :
    Block (fun p : Wide.Point (dim q) => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => q p.1) (fun p => r p.1) (fun p => p.2.val) :=
  ⟨h.member _,h.byRow,(ShortRows.cube h.poly).arg _,fun p => p.2.property⟩

theorem baseline (_h : Source n x q r) : Within n (quick q) (slow q) :=
  .by_le fun _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem total (h : Source n x q r) :
    Within n (fun i => mass (cube (q i).n) (fun s => (r i s).length * (q i).w)) (slow q) := by
  apply Within.by_le
  intro i
  rw [mass_mul_right]
  exact Nat.mul_le_mul_right _ (h.ready.count _)

theorem masksCost (h : Source n x q r) :
    Within n (fun i => 2^(q i).n) (slow q) :=
  loop_linear h.pos h.baseline

def compute (h : Source n x q r) :
    Work n x (fun i => (q i).best (r i)) (slow q) := by
  let f i s := (s,(q i).best (r i) s)
  have u := h.block.minimum
  have c : Work n x (fun i => (cube (q i).n).map (f i)) (slow q) := by
    apply ((h.dimension.fast.cube h.poly).code.budget h.masksCost).collect
      (w:=fun i s => (r i s).length*(q i).w) (((Fast.id _).snd.work _).both u)
    simp only [mass_add,mass_const,Nat.mul_one,length_cube]
    exact h.total.add h.masksCost
  apply (Wide.scatter (v:=fun i => (q i).best (r i)) h.poly h.pos h.baseline
    (bit_cost (b:=fun p => (q p.1).w+2) (fun _ => Digit.best_bound (h.ready.full _) _)
      ((Within.refl _ _).add ((Poly.const 2).within _))) c).change
  intro i; funext s
  by_cases e : s ∈ cube (q i).n
  · exact support_on _ e
  · simp [support,Digit.best,e]

def filterRows (h : Source n x q r) (g : Fast n x (fun i => (q i).best (r i))) :
    Work n x (fun i => (q i).next (r i)) (slow q) :=
  build (r:=fun i s => (r i s).flatMap ((q i).keep ((q i).best (r i) s)))
    (t:=fun i s => (r i s).length * (q i).w) h.dimension h.masksCost h.total
    (h.block.keep (g.member _))

def fallback (h : Source n x q r) :
    Work n x (fun i => (q i).step (r i)) (slow q) := by
  have p := (Fast.id (n:=n) (fun i => (x i,(q i).best (r i)))).snd
  exact h.compute.save ((p.work _).both ((h.attach _).filterRows p))

def step (h : Source n x q r) :
    Work n x (fun i => (q i).step (r i)) (payment q r) := by
  apply ((h.decision.weaken (b:=payment q r) (fun _ => Nat.le_add_right ..)).keep).thenDo
  apply Work.test (cond:=fun i => test (q i) (r i))
  · exact ((h.pull Subtype.val).success (fun i => i.property)).weaken (fun _ => Nat.le_add_right ..)
  · apply (h.pull Subtype.val).fallback.weaken
    intro i
    have hc := failure (h.ready.full _) i.property
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hc) (Nat.le_add_left ..)

end Source
end MSSC.Ultra
