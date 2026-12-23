module

public import Convolution.Heavy.Anchor

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Active rows and a variable-cost map on output masks. -/

namespace MSSC.Heavy

open Wide

def price (q : Digit) (r : Rows) :=
  budget q + volume q.n r + q.discard r * lanes q.n

abbrev fee {I : Type} (q : I → Digit) (r : I → Rows) := fun i => price (q i) (r i)
abbrev masks {I : Type} (q : I → Digit) := fun i => cube (q i).n

structure Active {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (r : I → Rows) where
  data : Given n x q
  get : Fast n x r
  full : ∀ i, Full (q i).n (r i)
  small : Small n (fun i => volume (q i).n (r i))

variable {A B I : Type} [Model A] [Model B] {n b : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

namespace Active

def attach (h : Active n x q r) (y : I → B) : Active n (fun i => (x i,y i)) q r :=
  ⟨h.data.attach y,h.get.attach y,h.full,h.small⟩

def row (h : Active n x q r) :
    Row (fun z : Wide.Point (dim q) => n z.1) (fun z => (x z.1,z.2.val))
      (fun z => q z.1) (fun z => z.2.val) (fun z => r z.1 z.2.val) := by
  have u := (ShortRows.cube h.data.poly).arg x
  exact ⟨h.data.member _,fun z => z.2.property,u.fast,(h.get.member _).get u,
    fun z => (h.full _ _ z.2.property).1,fun z => (h.full _ _ z.2.property).2,
    (h.small.reindex Sigma.fst).le fun z => mass_mem_le z.2.property (fun a => (r z.1 a).length)⟩

theorem baseFee (_h : Active n x q r) : Within n (base q) (fee q r) :=
  .by_le fun _ => Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem volumeFee (_h : Active n x q r) :
    Within n (fun i => volume (q i).n (r i)) (fee q r) :=
  .by_le fun _ => Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)

theorem masksFee (h : Active n x q r) :
    Within n (fun i => 2^(q i).n) (fee q r) :=
  (loop_linear h.data.pos h.data.shelf.pay).trans (h.data.shelf.once.trans h.baseFee)

end Active

def Given.fillVar {t : I → Mask → Nat} {f : I → Table} (h : Given n x q)
    (hb : Within n (base q) b)
    (w : Within n (fun i => mass (cube (q i).n) (t i)) b)
    (bound : ∀ i a, a ∈ cube (q i).n → (f i a).natAbs ≤ 2^((q i).w+2))
    (code : Act (fun z : Wide.Point (dim q) => n z.1) (fun z => speed q z.1)
      (fun z => (x z.1,z.2.val)) (fun z => f z.1 z.2.val)
      (fun z => t z.1 z.2.val)) :
    Act n (speed q) x (fun i => support (cube (q i).n) (f i)) b := by
  let g i a := (a,f i a)
  have ht := h.shelf.pay.trans (h.shelf.once.trans hb)
  have u := loop_linear h.pos ht
  have z := ((h.dimension.fast.cube h.poly).code.budget u).act (speed q)
  have he : Within n (fun i => mass (masks q i) (fun a => t i a+1)) b := by
    simp only [masks,mass_add,mass_const,Nat.mul_one,length_cube]
    exact w.add u
  have v := z.save ((Act.each (f:=g) (t:=t) (((Fast.id _).snd.act _ _).both code)).budget he)
  apply v.thenDo
  apply Work.act
  apply Wide.scatter h.poly h.pos ht _ ((Fast.id _).work _)
  exact bit_cost (b:=fun z => (q z.1).w+2) (fun z => bound _ _ z.2.property)
    ((Within.refl _ _).add ((Poly.const 2).within _))

end MSSC.Heavy
