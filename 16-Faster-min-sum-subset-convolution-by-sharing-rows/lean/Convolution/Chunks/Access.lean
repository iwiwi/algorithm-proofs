module

public import Convolution.Chunks.Collect
public import Convolution.Wide.Refine

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Pointwise computations on the original long signed input. All scans
here fit in a single call to the reduced equality algorithm. -/

namespace MSSC.Chunks
open Wide

abbrev dim {I : Type} (p : I → Input) := fun z => (p z).n
abbrev width {I : Type} (p : I → Input) := fun z => (p z).b+1
abbrev unitCost {I : Type} (p : I → Input) := fun z => peakRate (p z).n
abbrev speed {I : Type} (p : I → Input) := fun z => pace (p z).n
abbrev bill {I : Type} (p : I → Input) (k : I → Nat) := fun z => k z * peakRate (p z).n

structure Base {I A : Type} [Model A] (n : I → Nat) (x : I → A) (p : I → Input) where
  shelf : Shelf n (dim p) (width p)
  get : Fast n x (fun z => (p z).data)

abbrev Line {I A : Type} [Model A] (n : I → Nat) (x : I → A) (p : I → Input) (f : I → Table) :=
  Long (fun z : Wide.Point (dim p) => n z.1) (fun z => (p z.1).b+1)
    (fun z => (x z.1,z.2.val)) (fun z => f z.1 z.2.val)

variable {I J A B : Type} [Model A] [Model B] {n i w d : I → Nat} {x : I → A}
    {p : I → Input} {f : I → Table}

namespace Base

def pull (h : Base n x p) (a : J → I) :
    Base (fun z => n (a z)) (fun z => x (a z)) (fun z => p (a z)) :=
  ⟨h.shelf.pull a,h.get.pull a⟩

def attach (h : Base n x p) (a : I → B) : Base n (fun z => (x z,a z)) p :=
  ⟨h.shelf,h.get.attach a⟩

def dimension (h : Base n x p) : Param n x (dim p) := ⟨h.get.fst,h.shelf.dim⟩
def bits (h : Base n x p) : Known n x (fun z => (p z).b) :=
  ⟨h.get.snd.fst,h.shelf.small.le fun _ => Nat.le_succ _⟩

def num (h : Base n x p) : Known n x (width p) := h.bits.add (.nat _ 1)

def line (h : Base n x p) (v : Fast n x f) (hw : Within n w (width p))
    (hsize : ∀ z, ∀ s ∈ cube (p z).n, (f z s).natAbs ≤ 2^w z) : Line n x p f :=
  Long.read ((v.member _).get ((ShortRows.cube h.shelf.dim).arg x))
    (fun z => hsize _ _ z.2.property) (hw.reindex Sigma.fst)

def fill (h : Base n x p) (v : Line n x p f) :
    Work n x (fun z => support (cube (p z).n) (f z)) (unitCost p) :=
  Long.fill h.dimension h.shelf.pos h.shelf.pay v

def leading (h : Base n x p) (hi : Known n x i)
    (g : Fast n x f) (hg : ∀ z a, (f z a).natAbs < 2^(p z).b) :
    Line n x p (fun z => prefixTable (p z).n (p z).b (i z) (f z)) := by
  let l z := cube (p z).n
  have hb : Within n (fun z => (p z).b) (width p) := .by_le fun _ => Nat.le_succ _
  have u := h.line g hb (fun _ _ _ => Nat.le_of_lt (hg ..))
  have y := u.add ((Long.power h.bits hb).member l)
  have ht : Within n (fun z => (p z).b+1-i z) (width p) := .by_le fun _ => Nat.sub_le ..
  have v := y.down ((h.num.sub hi).member l) (ht.reindex Sigma.fst)
  have eq (z : Wide.Point (dim p)) :
      prefixTable (p z.1).n (p z.1).b (i z.1) (f z.1) z.2.val =
      highBits (p z.1).b (i z.1) (f z.1 z.2.val) := support_on _ z.2.property
  unfold Line
  simp only [eq]
  exact v

def left (h : Base n x p) (hi : Known n x i) : Line n x p (fun z => (p z).leftAt (i z)) :=
  h.leading hi h.get.snd.snd.fst fun _ => Input.smallF _

def right (h : Base n x p) (hi : Known n x i) : Line n x p (fun z => (p z).rightAt (i z)) :=
  h.leading hi h.get.snd.snd.snd fun _ => Input.smallG _

def state (h : Base n x p) (he : ∀ z, i z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (i z))) :
    Line n x p (fun z => (p z).state (i z)) :=
  h.line hh (Wide.Source.bound n p 2) (fun z _ _ => Input.state_bound _ _ (he z) _)

def twice (h : Base n x p) (he : ∀ z, i z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (i z))) :
    Line n x p (fun z => threshold (p z).n ((p z).state (i z)) 0) := by
  have u := h.state he hh
  have eq (z : Wide.Point (dim p)) :
      threshold (p z.1).n ((p z.1).state (i z.1)) 0 z.2.val =
      (p z.1).state (i z.1) z.2.val + (p z.1).state (i z.1) z.2.val := by
    rw [threshold,support_on _ z.2.property]; omega
  unfold Line
  simp only [eq]
  exact u.add u

end Base
end MSSC.Chunks
