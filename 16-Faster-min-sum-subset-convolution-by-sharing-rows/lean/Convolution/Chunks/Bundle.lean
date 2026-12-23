module

public import Convolution.Chunks.Width
public import Convolution.Wide.Search

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The tables and tags of an equality request are evaluated before
entering the prime search. Tags are long operands, even on a short list. -/

namespace MSSC.Chunks
open Wide

structure Bundle {I A : Type} [Model A] (n k : I → Nat) (x : I → A)
    (d w : I → Nat) (u : I → Data) where
  shelf : Shelf n d k
  dim : Param n x d
  width : Known n x w
  charge : Within n w k
  get : Fast n x u
  count : Poly n (fun i => (u i).tags.length)
  size : ∀ i, Short (u i) (w i)

variable {I J A B : Type} [Model A] [Model B] {n k d w : I → Nat} {x : I → A}
    {u : I → Data} {c t : I → Int}

omit [Model B] in
theorem poly_bill {l : I → List B} (hl : Poly n (fun i => (l i).length)) (k : I → Nat) :
    Within n (fun i => mass (l i) (fun _ => k i + 1)) k := by
  simp only [mass_const]
  have h := ((Within.refl n k).add ((Poly.const 1).within k)).factor hl
  exact h.mono (fun _ => Nat.le_of_eq (Nat.mul_comm ..))

def guardList (x : I → A) : Known n x (fun _ => guards) :=
  (Known.int x (-1)).cons ((Known.int x 0).cons ((Known.int x 1).cons (.nil x)))

namespace Bundle

def member (h : Bundle n k x d w u) (l : I → List B) :
    Bundle (fun z : AtList l => n z.1) (fun z => k z.1)
      (fun z => (x z.1,z.2.val)) (fun z => d z.1) (fun z => w z.1) (fun z => u z.1) :=
  ⟨h.shelf.pull Sigma.fst,h.dim.member l,h.width.member l,h.charge.reindex Sigma.fst,
    h.get.member l,h.count.reindex Sigma.fst,fun _ => h.size _⟩

def target (h : Bundle n k x d w u) (a : Fast n x t) (ha : ∀ i, t i ∈ (u i).tags)
    (b : Fast n x c) (hb : ∀ i, near (c i)) :
    let q := fun i => (u i).ask (d i) (w i) (t i) (c i)
    Work n x (fun i => (q i).data) (fun i => peakRate (d i)) := by
  intro q
  let l i := cube (d i)
  have v := h.get.snd.snd.fst.member l
  have hs := Long.read (v.get ((ShortRows.cube h.shelf.dim).arg x))
    (fun z => ((h.size z.1).1 z.2.val).2.2) (h.charge.reindex Sigma.fst)
  have ht := Long.read a (fun i => (h.size i).2 _ (ha i)) h.charge
  have ic : Small n c := Small.int ((Small.const 1).le (fun i => by
    have := hb i; unfold near at this; omega))
  have hz : Work n x (fun i => (q i).Z) (fun i => peakRate (d i)) :=
    Long.fill h.dim h.shelf.pos h.shelf.pay
      ((hs.add (ht.member l)).add (.short ((b.see ic).member l) _))
  exact (h.dim.fast.work _).both (((h.width.add (.nat _ 3)).fast.work _).both
    ((h.get.fst.work _).both ((h.get.snd.fst.work _).both hz)))

def one (h : Bundle n k x d w u) (ha : ∀ i, t i ∈ (u i).tags)
    (hb : ∀ i, near (c i)) :
    let q := fun i => (u i).ask (d i) (w i) (t i) (c i)
    Have n k (fun i => (q i).data) q := by
  intro q
  exact ⟨h.shelf,Fast.id _,h.width.small.add (.const 3),h.charge.add ((Poly.const 3).within _),
    fun i => (h.size i).ask (ha i) (hb i) _⟩

def choose (h : Bundle n k x d w u) (a : Fast n x t) (ha : ∀ i, t i ∈ (u i).tags)
    (b : Fast n x c) (hb : ∀ i, near (c i)) :
    let L := fun i => Wide.chosen ((u i).ask (d i) (w i) (t i) (c i))
    Certified (Act n (fun i => pace (d i)) x L (fun i => k i * peakRate (d i))) (Small n L) := by
  intro L
  obtain ⟨hw,hs⟩ := (h.one ha hb).search
  exact ⟨(((h.target a ha b hb).budget h.shelf.once).act _).thenDo hw,hs⟩

def evaluate (h : Bundle n k x d w u) (a : Fast n x t) (ha : ∀ i, t i ∈ (u i).tags)
    (b : Fast n x c) (hb : ∀ i, near (c i)) :
    let y := fun i => ((u i).ask (d i) (w i) (t i) (c i)).result
    Certified (Act n (fun i => pace (d i)) x y (fun i => k i * peakRate (d i))) (ShortTable n y) := by
  intro y
  obtain ⟨hw,hs⟩ := (h.one ha hb).answer
  exact ⟨(((h.target a ha b hb).budget h.shelf.once).act _).thenDo hw,hs⟩

end Bundle
end MSSC.Chunks
