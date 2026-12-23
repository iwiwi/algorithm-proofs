module

public import Convolution.Chunks.Save

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A fresh window starts from the current state. The old window is
still available to subsequent siblings. -/

namespace MSSC.Chunks
open Wide

variable {I A : Type} [Model A] {n i j d w k : I → Nat} {x : I → A} {p : I → Input}
    {r u : I → Data}

structure Plan {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (p : I → Input) (j k : I → Nat) where
  mark : I → Nat × Data
  work : Act n (speed p) x mark (bill p k)
  win : Window n (fun z => (x z,mark z)) p j (fun z => (mark z).1) (fun z => (mark z).2)

theorem shrink (h : Shelf n d (width p)) (hk : Small n k) (hp : ∀ i, 0 < k i)
    (hw : Within n k (width p)) : Shelf n d k :=
  ⟨h.dim,hk,hp,((Within.refl n (fun z => 2^d z)).product hw (fun _ => Nat.pow_pos (by decide))
    h.pos).trans h.pay,(hw.squared h.pos).trans h.fits⟩

def Base.commit (h : Base n x p) (hj : Known n x j) (he : ∀ z, j z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z)))
    (g : Bundle n k x (dim p) w u) (hk : Within n k (width p)) :
    let L := fun z => (u z).lock (p z).n (w z)
    let m := fun z => (MSSC.bits (L z)+2,Chunks.save (p z) (u z) (j z) (L z))
    Certified (Act n (speed p) x m (bill p k)) (Small n L) := by
  intro L m
  obtain ⟨a,hs⟩ := g.lock
  have v := (Fast.id (n:=n) (fun z => (x z,L z))).snd.see hs
  have hw := (v.bitSize.add (.const _ 2)).fast
  have b := (h.attach L).save (hj.attach L) he (hh.attach L) v (g.get.attach L) g.count
    (g.charge.trans hk) g.size
  exact ⟨a.saveLocal (((hw.work _).both b).budget g.shelf.once),hs⟩

def Window.restart (h : Window n x p i w r) (hj : Known n x j)
    (ha : ∀ z, i z ≤ j z) (he : ∀ z, j z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z))) (g : Shelf n (dim p) k)
    (hk : Within n k (width p)) (len : ∀ z, j z-i z ≤ k z) :
    Plan n x p j k := by
  let u z := atStart (p z) (r z) (i z) (j z)
  let a z := w z+2+(j z-i z)
  let L z := (u z).lock (p z).n (a z)
  let m z := (MSSC.bits (L z)+2,Chunks.save (p z) (u z) (j z) (L z))
  have hd := hj.sub h.index
  have hv : Known n x a := (h.wid.known.add (.nat _ 2)).add hd
  have hb : Within n a k := ((h.wid.poly.add (.const 2)).within k).add (.by_le len)
  have hc : Poly n (fun z => (u z).tags.length) := by
    simp only [u,atStart,Chunks.load,Data.tags,List.length_map]; exact h.count
  have hs : ∀ z, Short (u z) (a z) := fun z => (h.size z).start (ha z) (he z)
  have cl : Work n x u (unitCost p) :=
    h.load hj hd ((Within.by_le len).trans hk) (h.base.state he hh)
  have bu : Bundle n k (fun z => (x z,u z)) (dim p) a u :=
    ⟨g,h.base.dimension.attach _,hv.attach u,hb,(Fast.id _).snd,hc,hs⟩
  obtain ⟨cw,sw⟩ := (h.base.attach u).commit (hj.attach u) he (hh.attach u) bu hk
  have v := Fast.id (n:=n) (fun z => (x z,m z))
  refine ⟨m,(cl.budget g.once).saveAct cw,
    h.base.attach m,hj.attach m,he,⟨v.snd.fst,sw.bits_nat.add (.const 2)⟩,v.snd.snd,
    save_count (u:=u) hc p j L,?_,?_⟩
  · exact fun z => (h.valid z).refresh (ha z) (he z) (hs z)
  · exact fun z => save_narrow _ _ _ _ ((u z).positive ..)

end MSSC.Chunks
