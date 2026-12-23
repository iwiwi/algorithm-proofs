module

public import Convolution.Select.Min

@[expose] public section
set_option autoImplicit false

/-! Scan and select with a separate uniform work budget per candidate. -/

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C] {n b c d : I → Nat} {x : I → A} {l : I → List B}

def Batch.scored {f : I → B → C} (h : Batch n x l b)
    (hf : Work (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => c p.1))
    (hc : Within n (fun i => (l i).length * c i) b) :
    Batch n x (fun i => (l i).map (f i)) b := by
  refine ⟨h.code.collect (w := fun i _ => c i) hf ?_,by simp only [List.length_map]; exact h.count⟩
  simp only [mass_const,Nat.mul_add,Nat.mul_one]
  exact hc.add h.count

def Batch.minimize [Sized B] {v : I → B} {f : I → B → Nat}
    (h : Batch n x l b) (hs : ShortRows n l) (hb : Small n b) (hv : Known n x v)
    (hf : Work (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => c p.1))
    (sf : Small (fun p : AtList l => n p.1) (fun p => f p.1 p.2.val))
    (hc : Within n (fun i => (l i).length * c i) b) :
    Work n x (fun i => MSSC.select (l i) (v i) (f i)) b := by
  have hx := h.scored (c := c) (f := fun i z => (z,f i z))
    (((Fast.id _).snd.work _).both hf) hc
  exact (hx.cheapest (.image (Small.pair hs sf)) hb (hv.pair (.nat _ 0))).finish (Fast.id _).fst

def Batch.total {f : I → B → Int} (h : Batch n x l b) (hb : Small n b)
    (hf : Known (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val)) : Work n x (fun i => MSSC.total (l i) (f i)) b := by
  have hu := (Known.bit _ false).pair hf
  have he := h.map (f := fun i z => (false,f i z)) hu.fast
  have hv := he.scatter (.image hu.small) (Small.ofWithin he.count hb)
  apply (hv.finish ((Fast.id _).get (.bit _ false))).change
  intro i
  simp [scatter_apply]

omit [Model B] in
theorem Small.mass {f : I → B → Nat} (hl : Small n (fun i => (l i).length))
    (hf : Small (fun z : AtList l => n z.1) (fun z => f z.1 z.2.val)) :
    Small n (fun i => MSSC.mass (l i) (f i)) := by
  have hs := (Small.sum (g := fun i u => (f i u : Int)) hl hf.cast).toNat
  simpa only [← mass_as_total,Int.toNat_natCast] using hs

def Batch.mass {f : I → B → Nat} (h : Batch n x l b) (hb : Small n b)
    (hf : Known (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val)) : Work n x (fun i => MSSC.mass (l i) (f i)) b := by
  have hw := h.total (f := fun i u => (f i u : Int)) hb hf.cast
  have hs := Small.sum (g := fun i u => (f i u : Int)) (Small.ofWithin h.count hb) hf.small.cast
  apply (hw.finish (((Fast.id _).see hs).toNat.fast)).change
  intro i
  simp only [← mass_as_total,Int.toNat_natCast]

theorem Small.selected [Sized B] (h : ShortRows n l) (hp : ∀ i, 0 < (l i).length)
    (v : I → B) (f : I → B → Nat) :
    Small n (fun i => select (l i) (v i) (f i)) :=
  h.at_mem fun i => (select_spec (hp i) _ _).1

end MSSC
