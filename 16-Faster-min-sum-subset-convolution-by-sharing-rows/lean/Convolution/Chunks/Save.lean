module

public import Convolution.Chunks.Window

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Construct all three new offset tables and the new tag list from
the explicitly computed modulus. -/

namespace MSSC.Chunks
open Wide

variable {A I : Type} [Model A] {n j w L : I → Nat} {x : I → A} {p : I → Input}
    {u : I → Data} {f v : I → Table}

namespace Base

def compress (h : Base n x p) (hf : Line n x p f) (hl : Known n x L)
    (hv : Fast n x v) (hw : Within n w (width p)) (he : ∀ z a, (v z a).natAbs ≤ 2^w z) :
    Work n x (fun z => Chunks.compress (p z).n (f z) (v z) (L z)) (unitCost p) :=
  h.fill (hf.sub ((h.line hv hw fun _ _ _ => he ..).mod (hl.cast.member _)))

def carries (h : Base n x p) (hl : Known n x L) (hu : Fast n x u)
    (hc : Poly n (fun z => (u z).tags.length))
    (hw : Within n w (width p)) (he : ∀ z, Short (u z) (w z)) :
    Work n x (fun z => (u z).carries (L z)) (unitCost p) := by
  let l z := (u z).jobs
  have hv : Within n (width p) (unitCost p) :=
    h.shelf.pay.mono fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hs : Small (fun z : AtList l => n z.1) (fun z => z.2.val.2) :=
    Small.int ((Small.const 1).le fun z => by
      have : near z.2.val.2 := guard_iff.mp (mem_cross.mp z.2.property).2; unfold near at this; omega)
  have a := Fast.id (n:=fun z => n z.1) (fun z : AtList l => (x z.1,z.2.val))
  have b := Long.read a.snd.fst (fun z => (he z.1).2 _ (mem_cross.mp z.2.property).1)
    (hw.reindex Sigma.fst)
  have m := hl.cast.member l
  have c := (b.mod m).add (.short ((a.snd.snd.see hs).imul m) _)
  have j := jobs (u:=u) hu.snd.snd.snd hc
  exact ((j.work _).collect (f:=fun z a => a.1 % (L z:Int) + a.2 * (L z:Int))
    (w:=fun z _ => width p z) c.code (poly_bill (job_count hc) _)).budget hv

def save (h : Base n x p) (hj : Known n x j) (he : ∀ z, j z ≤ (p z).b+1)
    (hh : Fast n x (fun z => (p z).state (j z))) (hl : Known n x L) (hu : Fast n x u)
    (hc : Poly n (fun z => (u z).tags.length))
    (hw : Within n w (width p)) (hs : ∀ z, Short (u z) (w z)) :
    Work n x (fun z => Chunks.save (p z) (u z) (j z) (L z)) (unitCost p) := by
  have a := h.compress (h.left hj) hl hu.fst hw (fun z s => ((hs z).1 s).1)
  have b := h.compress (h.right hj) hl hu.snd.fst hw (fun z s => ((hs z).1 s).2.1)
  have c := h.compress (h.state he hh) hl hu.snd.snd.fst hw (fun z s => ((hs z).1 s).2.2)
  exact a.both (b.both (c.both (h.carries hl hu hc hw hs)))

end Base

theorem save_count (hc : Poly n (fun z => (u z).tags.length)) (p : I → Input) (j L : I → Nat) :
    Poly n (fun z => (save (p z) (u z) (j z) (L z)).tags.length) := by
  simp only [save,Data.tags,Data.carries,List.length_map,length_cross]
  exact hc.mul (.const _)

end MSSC.Chunks
