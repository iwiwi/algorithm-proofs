module

public import Convolution.Ultra.Answer

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Compute the coefficient matrix from the short equations. The
selection program generates columns only in the specified range. -/

namespace MSSC.Ultra
open Heavy Pivot

variable {I A : Type} [Model A] {x : I → A} {n d j k : I → Nat}
    {a : I → Item} {e : I → Eqn} {l : I → List Eqn}

def single (hj : Known n x j) (hk : Known n x k) :
    Known n x (fun i => unit (k i) (j i)) :=
  (Known.choose (hj.eq hk) (.int _ 1) (.int _ 0)).change fun _ => by simp [unit]

def terms (hd : Param n x d) (hj : Known n x j) (ha : Known n x a) :
    Known n x (fun i => atom (d i) (a i) (j i)) := by
  have t := Known.nat (n:=n) x 2
  have b := single hj (t.add ha.fst.ordinal)
  have c := single hj ((t.add hd.pow2).add ha.snd.fst.ordinal)
  exact (b.iadd c).iadd (ha.snd.snd.imul (single hj (.nat _ 1)))

def makeForm (hd : Param n x d) (hm : Param n x (fun i => count (d i)))
    (he : Known n x e) :
    Known n x (fun i => row (count (d i)) (form (d i) (e i))) := by
  let b i := List.range (count (d i))
  have h := hm.known.indices
  have g := he.member b
  have p := (hd.pull (fun z : AtList b => z.1)).attach (fun z => z.2.val)
  have t := (terms p h g.fst).isub (terms p h g.snd.fst)
  exact (Known.rangeList hm.fast hm.poly).map (f:=fun i => form (d i) (e i))
    (t.isub (g.snd.snd.imul (single h (.nat _ 0))))

def equationDefault (x : I → A) : Known n x (fun _ => (blank,blank,(0:Int))) := by
  have h : Known n x (fun _ => blank) := Known.pair (.nil _) (.pair (.nil _) (.int _ 0))
  exact h.pair (h.pair (.int _ 0))

def select (hd : Param n x d) (hp : Poly n (fun i => 2^d i))
    (hl : Known n x l) (ok : ∀ i, SmallRows (count (d i)) (form (d i)) (l i)) :
    Fast n x (fun i => keep (count (d i)) (form (d i)) (l i)) := by
  have hm : Param n x (fun i => count (d i)) :=
    ⟨(((Known.nat _ 2).add hd.pow2).add hd.pow2).fast,((Poly.const 2).add hp).add hp⟩
  exact program hm hl (equationDefault x) ok
    (makeForm ((hd.pull Sigma.fst).attach _) ((hm.pull Sigma.fst).attach _)
      (ShortRows.arg hl.small.items _))

end MSSC.Ultra
