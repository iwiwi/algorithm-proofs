module

public import Convolution.Stream.Bound
public import Convolution.Wide.Witness

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- Linear scans before and after the split recursion. In the middle
the magnitude bound is enlarged from b to n+b bits. -/
def tuned (p : Program) (r : Schedule) (q : Program) (fuel m n b : Nat) (f g : List Int) :
    Option Datum := do
  let data ← execute fuel p (arrays n b f g)
  let h ← stream r fuel m (n+b) (n-m)
    (decodeList data.snd.snd.fst) (decodeList data.snd.snd.snd)
  execute fuel q (.pair (.num n) (array h))

/-- Both conversion programs pay their full cumulative allocations.
The overhead covers the external arrays, decoding and control. -/
def Tuned (p : Program) (r : Schedule) (q : Program) (m n b : Nat) (f g : List Int)
    (out : Datum) (t s : Nat) :=
  ∃ (a c z : List Int) (i j u v : Nat),
    BlockFits n (n+b) a ∧ BlockFits n (n+b) c ∧ BlockFits n (n+b+1) z ∧
    Time p (arrays n b f g) (arrays n (n+b) a c) i ∧
    Space p (arrays n b f g) (arrays n (n+b) a c) (32*i) ∧
    Stages r m (n+b) (n-m) a c z u v ∧
    Time q (.pair (.num n) (array z)) out j ∧ Space q (.pair (.num n) (array z)) out (32*j) ∧
    scanCost n (n+b)+i+u+j ≤ t ∧ scanCost n (n+b)+32*i+v+32*j ≤ s

namespace Tuned
variable {p q : Program} {r : Schedule} {m n b t s : Nat} {f g : List Int} {out : Datum}

theorem evaluates (h : Tuned p r q m n b f g out t s) (fuel : Nat) (hf : fuel ≥ t) :
    tuned p r q fuel m n b f g = some out := by
  obtain ⟨a,c,z,i,j,u,v,_,_,_,hi,_,hu,hj,_,ht,_⟩ := h
  have he := hi.computes (b := fuel) (by omega)
  have hg := hu.evaluates fuel (by omega)
  have hw := hj.computes (b := fuel) (by omega)
  simp only [tuned,he]
  simp [arrays,Datum.snd,Datum.fst,decode_array,hg,hw]

theorem unique {t' s' : Nat} {y : Datum}
    (h : Tuned p r q m n b f g out t s) (g' : Tuned p r q m n b f g y t' s') : out = y :=
  Option.some.inj ((h.evaluates _ (Nat.le_max_left _ _)).symm.trans
    (g'.evaluates _ (Nat.le_max_right _ _)))

end Tuned
end MSSC
