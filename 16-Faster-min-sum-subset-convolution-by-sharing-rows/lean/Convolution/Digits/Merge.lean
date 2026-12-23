module

public import Convolution.Digits.Descend

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Reconstruct one level of minimum tables by indexed reads.
The high minimum need not be a single digit. Its two guard bits
are included in the charge. -/

namespace MSSC.Heavy

open Wide

variable {A I : Type} [Model A] {zeta n j t a w d : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows} {f g : I → Table}

def mergeTables (hd : Param n x d) (hw : Work n x w w) (hp : ∀ i, 0 < w i)
    (hf : Fast n x f) (hg : Fast n x g)
    (bf : ∀ i a, (f i a).natAbs ≤ 2^(w i+2)) (bg : ∀ i a, (g i a).natAbs ≤ 2^(w i+2)) :
    Work n x (fun i => Digit.fuse (d i) (w i) (f i) (g i)) (fun i => 2^d i*w i) := by
  let l i := cube (d i)
  have p := (ShortRows.cube hd.poly).arg x
  have b : Within n (fun i => w i+2) w := (Within.refl _ _).add ((Poly.const 2).within _)
  have u := Long.read ((hf.member l).get p) (fun _ => bf ..) (b.reindex Sigma.fst)
  have v := Long.read ((hg.member l).get p) (fun _ => bg ..) (b.reindex Sigma.fst)
  have z : Work (fun p : Wide.Point d => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => w p.1) (fun p => w p.1) := (Fast.id _).fst.before (hw.pull Sigma.fst)
  exact Long.fill hd hp (.refl _ _) ((u.shl z (.refl _ _)).add v)

namespace DigitTree

def parent (h : DigitTree n x q t zeta) (hj : Param n x j) (lt : ∀ i, j i < t i)
    (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).values (r i) (j i+1)))
    (ha : Known n x a) (hi : ∀ i, a i < 2^j i) :
    Work n x (fun i => (q i).answer (r i) (j i) (a i))
      (fun i => conversion (q i) (zeta i) (t i) (j i)) := by
  let y i := (q i).answer (r i) (j i+1)
  let w i := span (zeta i) (t i) (j i+1)
  have u := (Known.nat _ 2).mul ha
  have hx (i) : 2*a i+1 < 2^(j i+1) := by
    rw [Nat.pow_succ]; have := hi i; omega
  have rd {b : I → Nat} (hb : Known n x b) (e : ∀ i, b i < 2^(j i+1)) :
      Fast n x (fun i => y i (b i)) :=
    readLine (m:=fun i => 2^(j i+1)) (f:=y) g (Fast.zeroTable _) hb e
  have eq (i k) : ((q i).node (j i+1) k).w = w i := Digit.node_width (h.size i) (lt i) _
  have bd (i k s) : (y i k s).natAbs ≤ 2^(w i+2) := by
    have e := Digit.answer_bound (hr i) (j i+1) k s
    rwa [eq] at e
  have z := mergeTables h.dimCode (h.widthAt (hj.add (.const _ 1))) (fun _ => h.span_pos ..)
    (rd u fun i => Nat.lt_trans (Nat.lt_succ_self _) (hx i))
    (rd (u.add (.nat _ 1)) hx) (fun i => bd i (2 * a i)) (fun i => bd i (2 * a i+1))
  apply (z.change ?_).weaken
  · intro i
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (Nat.le_succ _) _)))
  · intro i
    have e := Digit.combine (hr i) (j i) (a i)
    rwa [eq] at e

def merge (h : DigitTree n x q t zeta) (hj : Param n x j) (lt : ∀ i, j i < t i)
    (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).values (r i) (j i+1))) :
    Work n x (fun i => (q i).values (r i) (j i)) (traffic q) := by
  let l i := List.range (2^j i)
  have z := (h.member l).parent (hj.member l) (fun _ => lt _) (r:=fun a => r a.1)
    (fun _ => hr _) (g.member l) (indexCode hj.pow2) (fun p => List.mem_range.mp p.2.property)
  exact buildLine (f:=fun i => (q i).answer (r i) (j i)) hj.pow2
    (fun _ => h.conv_pos ..) (h.level_cost fun i => Nat.le_of_lt (lt i)) z

end DigitTree
end MSSC.Heavy
