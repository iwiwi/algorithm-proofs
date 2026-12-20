module

public import Coord.Switch

/-!
# Conditioning on three coordinates

Writing the three settings before querying an arbitrary earlier signal
removes all dependence on their actual values. All other coordinates
retain their original laws.
-/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

structure Triple (S : Nat) where
  a : Switch S
  b : Switch S
  e : Switch S

abbrev Table (α : Type) := Bool → Bool → Bool → α

def mix3 (p q r : Rat) (f : Table Rat) : Rat :=
  mix p (mix q (mix r (f false false false) (f false false true))
               (mix r (f false true false) (f false true true)))
        (mix q (mix r (f true false false) (f true false true))
               (mix r (f true true false) (f true true true)))

namespace Triple
variable {S : Nat} {c : Scope S} {μ : Law S} {o : Bool} {t : Triple S}

def dual (t : Triple S) : Triple S := ⟨t.a.dual,t.b.dual,t.e.dual⟩

def touch (t : Triple S) := t.a.touch ++ t.b.touch ++ t.e.touch
def uniform (t : Triple S) (μ : Law S) := ∀ i ∈ t.touch, μ i = unifLaw

structure Legal (t : Triple S) (c : Scope S) : Prop where
  a : t.a.legal c
  b : t.b.legal c
  e : t.e.legal c
  ab : t.a.disjoint t.b
  ae : t.a.disjoint t.e
  be : t.b.disjoint t.e

theorem Legal.dual (h : t.Legal c) : t.dual.Legal c := by
  refine ⟨h.a.dual,h.b.dual,h.e.dual,?_,?_,?_⟩ <;>
    simp only [Triple.dual,Switch.disjoint,Switch.touch_dual]
  · exact h.ab
  · exact h.ae
  · exact h.be

theorem Legal.next (h : t.Legal c) : t.Legal c.next :=
  ⟨h.a.next,h.b.next,h.e.next,h.ab,h.ae,h.be⟩

@[simp] theorem touch_dual (t : Triple S) : t.dual.touch = t.touch := by simp [dual,touch]

theorem uniform.dual (h : t.uniform μ) : t.dual.uniform μ := by
  simpa only [uniform,touch_dual] using (show ∀ i ∈ t.dual.touch, μ i = unifLaw from
    fun i hi => h i (by simpa using hi))

theorem uniform.unpack (h : t.uniform μ) :
    t.a.uniform μ ∧ t.b.uniform μ ∧ t.e.uniform μ := by
  simp only [uniform,touch,List.mem_append] at h
  exact ⟨fun i hi => h i (.inl (.inl hi)),fun i hi => h i (.inl (.inr hi)),fun i hi => h i (.inr hi)⟩

def patch (t : Triple S) (o : Bool) (x : World S) (u v w : Bool) : World S :=
  t.a.write o (t.b.write o (t.e.write o x w) v) u

def val {α : Type} (t : Triple S) (c : Scope S) (o : Bool) (x : World S)
    (f : Table α) : α := f (t.a.bit c o x) (t.b.bit c o x) (t.e.bit c o x)

def mean (t : Triple S) (c : Scope S) (o : Bool) (f : Table Rat) : Rat :=
  mix3 (t.a.bias c o) (t.b.bias c o) (t.e.bias c o) f

theorem patch_visible {x y : World S} (t : Triple S) (o : Bool)
    (he : c.agree x y) (u v w : Bool) : c.agree (t.patch o x u v w) (t.patch o y u v w) :=
  t.a.write_good o u (t.b.write_good o v (t.e.write_good o w he))

theorem patch_mono {x y : World S} (t : Triple S)
    (he : up o x y) {i j k u v w : Bool} (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w) :
    up o (t.patch o x i j k) (t.patch o y u v w) :=
  t.a.write_up (t.b.write_up (t.e.write_up he hk) hj) hi

theorem Legal.current (h : t.Legal c) (o : Bool) (x : World S) :
    c.agree (t.val c o x (t.patch o x)) x :=
  (t.a.write_good o (t.a.bit c o x)
    ((t.b.write_good o (t.b.bit c o x) (Switch.write_current h.e o x)).trans
      (Switch.write_current h.b o x))).trans (Switch.write_current h.a o x)

theorem Legal.forget (h : t.Legal c) (o : Bool) (u v w : Bool) (i : Fin S) (hi : i ∈ t.touch)
    (x : World S) (z : Atom) : t.patch o (setCoord x i z) u v w = t.patch o x u v w := by
  unfold patch
  simp only [touch,List.mem_append] at hi
  rcases hi with ((ha|hb)|he)
  · simp only [Switch.write_comm h.ab o _ u v,Switch.write_comm h.ae o _ u w]
    exact congrArg (fun x => t.b.write o (t.e.write o x w) v) (t.a.write_kills o u i ha x z)
  · simp only [Switch.write_comm h.be o _ v w]
    exact congrArg (fun x => t.a.write o (t.e.write o x w) u) (t.b.write_kills o v i hb x z)
  · exact congrArg (fun x => t.a.write o (t.b.write o x v) u) (t.e.write_kills o w i he x z)

theorem Legal.sample (h : t.Legal c) (o : Bool) (hμ : IsLaw μ) (hu : t.uniform μ)
    (F : World S → Table Rat)
    (hf : ∀ i ∈ t.touch, ∀ x z, F (setCoord x i z) = F x) :
    E μ (fun x => t.val c o x (F x)) = E μ (fun x => t.mean c o (F x)) := by
  obtain ⟨ha,hb,he⟩ := hu.unpack
  simp only [touch,List.mem_append] at hf
  let f := fun x u v => mix (t.e.bias c o) (F x u v false) (F x u v true)
  let g := fun x u => mix (t.b.bias c o) (f x u false) (f x u true)
  refine Eq.trans (h.e.sample o hμ he (fun w x => F x (t.a.bit c o x) (t.b.bit c o x) w)
    (fun w i hi x z => by simp only [hf i (.inr hi),h.ae.symm.read c o i hi,h.be.symm.read c o i hi])) ?_
  refine Eq.trans (h.b.sample o hμ hb (fun v x => f x (t.a.bit c o x) v)
    (fun v i hi x z => by simp only [f,hf i (.inl (.inr hi)),h.ab.symm.read c o i hi])) ?_
  exact h.a.sample o hμ ha (fun u x => g x u)
    (fun u i hi x z => by simp only [g,f,hf i (.inl (.inl hi))])

theorem Legal.mean (h : t.Legal c) (o : Bool) (hμ : IsLaw μ) (hu : t.uniform μ)
    (F : Table Rat) : E μ (fun x => t.val c o x F) = t.mean c o F :=
  (h.sample o hμ hu (fun _ => F) (fun _ _ _ _ => rfl)).trans (expProd_const μ hμ _)

end Triple
end Coordinated
