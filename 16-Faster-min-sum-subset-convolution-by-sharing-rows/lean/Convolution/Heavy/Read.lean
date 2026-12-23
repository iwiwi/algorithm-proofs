module

public import Convolution.Heavy.Row

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Reading the congruence of one cut uses only short integers. -/

namespace MSSC.Heavy

theorem residue_identity (x y t g p : Int) :
    (x%p + y%p + g*(t%p))%p = (x+y+g*t)%p := by
  rw [Int.add_emod,Int.add_emod (x+y),Int.add_emod (x%p),Int.add_emod x y,
    Int.mul_emod g (t%p),Int.mul_emod g t]
  simp only [Int.emod_emod]

variable {A I : Type} [Model A] {n p : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {a : I → Item}

def cached (h : Fast n x (fun i => (q i).cache))
    (hp : Known n x p) (hk : ∀ i, p i ∈ keys (q i).w) :
    Fast n x (fun i => (q i).entry (p i)) := by
  have z : Fast n x (fun _ => (fun _ : Mask => (0:Int))) := Fast.zeroTable _
  exact ((h.get hp).head (z.pair (z.pair (.lit _ 0)))).change fun i => Digit.cached (hk i) _

def remainder {f : I → Table} {d : I → Nat} {k : I → Mask}
    (h : Fast n x (fun i => red (d i) (f i) (p i))) (hk : Known n x k)
    (hs : ∀ i, k i ∈ cube (d i)) (hp : Known n x p) (e : ∀ i, 0 < (p i:Int)) :
    Known n x (fun i => f i (k i) % (p i:Int)) :=
  ((h.get hk).change fun i => support_on _ (hs i)).see (hp.small.cast.imod _ e)

def residue (h : Fast n x (fun i => (q i).cache))
    (hp : Known n x p) (hk : ∀ i, p i ∈ keys (q i).w) (ha : Known n x a)
    (hs : ∀ i, s i ∈ cube (q i).n) (hv : ∀ i, Eligible (s i) (a i)) :
    Known n x (fun i => (q i).val (a i) % (p i:Int)) := by
  have e (i) : 0 < (p i:Int) := by have := (prime (hk i)).pos; omega
  have v := cached h hp hk
  have l := remainder v.fst ha.fst (fun i => (sides (hs i) (hv i)).1) hp e
  have r := remainder v.snd.fst ha.snd.fst (fun i => (sides (hs i) (hv i)).2) hp e
  have t : Known n x (fun i => (2:Int)^(q i).w % (p i:Int)) :=
    v.snd.snd.see (hp.small.cast.imod _ e)
  exact (((l.iadd r).iadd (ha.snd.snd.imul t)).imod hp.cast e).change fun _ => residue_identity ..

end MSSC.Heavy
