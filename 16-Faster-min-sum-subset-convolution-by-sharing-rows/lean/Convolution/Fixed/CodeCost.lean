module

public import Convolution.Fixed.Code
public import Convolution.Rate.Work

@[expose] public section
set_option autoImplicit false

/-! Generation and scoring of all 2^m prospective columns, each against
2^j old addresses on iteration j. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n m t : I → Nat} {x : I → A} {c : I → Code} {D : I → Mask}

def Known.measure (h : Known n x D) (g : Param n x m) :
    Known n x (fun i => MSSC.measure (m i) (D i)) :=
  g.pow2.mul (h.rank.fac.mul (g.sub h.rank).fac)

def Known.extend (h : Known n x c) (g : Known n x D) :
    Known n x (fun i => MSSC.extend (c i) (D i)) :=
  h.zipWith g (.nil _) (.bit _ false) (fun u x => x::u) (fun u x => x.cons u)

def Param.replicate [Sized B] {a : I → B} (h : Param n x m) (ha : Known n x a) :
    Known n x (fun i => List.replicate (m i) (a i)) := by
  apply ((Known.rangeList h.fast h.poly).map (f := fun i _ => a i) (ha.member _)).change
  intro i
  apply List.ext_getElem (by simp)
  intro j _ _; simp

theorem Small.matrix (hm : Poly n m) (ht : Poly n t) :
    Small n (fun i => MSSC.matrix (m i) (t i)) := by
  apply Small.list (by simpa only [matrix_length] using hm)
  apply Small.bools
  exact (ht.reindex Sigma.fst).mono fun z => Nat.le_of_eq (matrix_bits _ _ _ z.2.property)

def shiftCost_work (hm : Param n x m) (ht : Param n x t) (hc : Known n x c)
    (hd : Known n x D) :
    Certified (Work n x (fun i => shiftCost (m i) (t i) (c i) (D i)) (fun i => 2^t i))
      (Small n (fun i => shiftCost (m i) (t i) (c i) (D i))) := by
  let l i := cube (t i)
  let f i v := measure (m i) (bxor (shift (c i) v) (D i))
  have hv := (ShortRows.cube ht.poly).arg x
  have he := (((hc.member l).shift hv).bxor (hd.member l)).measure (hm.member l)
  have hb := ht.fast.cube ht.poly
  exact ⟨hb.mass (f := f) ht.pow2.small he,
    Small.mass (f := f) (Small.ofWithin hb.count ht.pow2.small) he.small⟩

def column_work (hm : Param n x m) (ht : Param n x t) (hc : Known n x c) :
    Work n x (fun i => column (m i) (t i) (c i)) (fun i => 2^m i * 2^t i) := by
  let l i := cube (m i)
  let f i := shiftCost (m i) (t i) (c i)
  have hs := ShortRows.cube hm.poly
  have hl := (hm.fast.cube hm.poly).grow (b := fun i => 2^m i * 2^t i)
    (.by_le fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  obtain ⟨hf,sf⟩ := shiftCost_work (hm.member l) (ht.member l) (hc.member l) (hs.arg x)
  exact hl.minimize (c := fun i => 2^t i) (f := f) hs (hm.pow2.small.mul ht.pow2.small)
    (.nil _) hf sf (.by_le fun _ => by simp)

def matrix_work (hm : Param n x m) (ht : Param n x t) :
    Work n x (fun i => matrix (m i) (t i)) (fun i => 2^m i * 2^t i) := by
  let s i j := matrix (m i) j
  let X := fun p : Tick t => (x p.1,p.2.val,s p.1 p.2.val)
  let N := fun p : Tick t => n p.1
  let C := fun p : Tick t => s p.1 p.2.val
  let R := fun p : Tick t => column (m p.1) p.2.val (C p)
  apply Work.iterate s ht.fast ht.poly ((hm.replicate (Known.nil (B := Bool) _)).fast.work _)
  have pm : Param N X (fun p => m p.1) := ⟨hm.fast.tick t s,hm.poly.reindex Sigma.fst⟩
  have pj : Param N X (fun p => p.2.val) := ⟨(Fast.id _).snd.fst,ht.poly.tick⟩
  have pc : Known N X C := (Fast.id _).snd.snd.see (Small.matrix pm.poly pj.poly)
  have h := column_work pm pj pc
  have sr : Small N R := Small.bools (pm.poly.mono fun _ => Nat.le_of_eq (column_length ..))
  apply (h.weaken (fun p => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt p.2.isLt)))).save
  exact ((pc.attach R).extend ((Fast.id _).snd.see sr)).fast.work _

end MSSC
