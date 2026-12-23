module

public import Convolution.Heavy.Read

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Materialize the sample in order, including repeated occurrences.
The unused tail of the last prime cycle has length below the pool size. -/

namespace MSSC.Heavy

abbrev scanCost {I : Type} (q : I → Digit) (l : I → List Item) :=
  fun i => (l i).length + (q i).w

namespace Row

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item}

def repeatList {g : I → List Nat} {t b : I → Nat}
    (h : Fast n x g) (ht : Known n x t) (hg : Small n (fun i => (g i).length))
    (hg' : Within n (fun i => (g i).length) b) (hw : Within n t b)
    (hc : Within n (fun i => ((List.range (t i/(g i).length+1)).flatMap fun _ => g i).length) b) :
    Work n x (fun i => (List.range (t i/(g i).length+1)).flatMap fun _ => g i) b := by
  let k i := (g i).length
  let r i := t i/k i + 1
  have hr : Within n r b :=
    (hw.add ((Poly.const 1).within _)).mono (fun _ => Nat.add_le_add_right (Nat.div_le_self ..) _)
  have l : Work n x k b := h.before ((Work.length g).budget (hg'.add ((Poly.const 1).within _)))
  apply l.save
  let y i := (x i,k i)
  have a : Known n y r := ((ht.attach k).div ((Fast.id y).snd.see hg)).add (.nat _ 1)
  have z := (Batch.range a).grow hr
  exact z.code.concatFast (f:=fun i _ => g i) z.count hc ((h.attach k).member _)

def tapeCode (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hl : Known n x (fun i => (l i).length)) :
    Work n x (fun i => tape (q i).w (l i).length) (scanCost q l) := by
  let k i := (poolOf q i).length
  let b := scanCost q l
  have hc : Within n k b := h.data.count.trans (.by_le fun _ => Nat.le_add_left ..)
  have hu : Small n k := Small.ofWithin h.data.count h.data.wid.small
  have hw : Within n (fun i => (l i).length) b := .by_le fun _ => Nat.le_add_right ..
  have ht : Within n (fun i => (tape (q i).w (l i).length).length) b :=
    (hw.add hc).mono fun i => (tape_bounds (q i).w (l i).length).2
  exact repeatList hp hl hu hc hw ht

def sampleCode (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hl : Known n x (fun i => (l i).length)) :
    Batch n x (fun i => sample (q i).w (l i)) (scanCost q l) := by
  have hw : Within n (fun i => (l i).length) (scanCost q l) := .by_le fun _ => Nat.le_add_right ..
  exact ⟨((h.get.work _).both (h.tapeCode hp hl)).thenDo
    ((Work.zip _ _).budget (hw.add ((Poly.const 1).within _))),
    by simp only [sample_length]; exact hw⟩

def histogram (h : Row n x q s l) (hp : Fast n x (poolOf q))
    (hl : Known n x (fun i => (l i).length)) (hc : Fast n x (fun i => (q i).cache)) :
    Certified (Work n x (fun i => hist (q i).w (l i) (q i).val) (scanCost q l))
      (ShortTable n (fun i => hist (q i).w (l i) (q i).val)) := by
  let a i := sample (q i).w (l i)
  let N (z : AtList a) := n z.1
  let X (z : AtList a) := (x z.1,z.2.val)
  have u := Fast.id (n:=N) X
  have mem (z : AtList a) : z.2.val.1 ∈ l z.1 := (List.of_mem_zip z.2.property).1
  have key (z : AtList a) : z.2.val.2 ∈ poolOf q z.1 := sample_key z.2.property
  have p := u.snd.snd.see ((h.data.short.pull Sigma.fst).at_mem key)
  have t := u.snd.fst.see ((h.short.pull Sigma.fst).at_mem mem)
  have g := residue (s:=fun z : AtList a => s z.1) (hc.member a) p key t
    (fun _ => h.valid _) (fun z => h.eligible _ _ (mem z))
  have w := (p.pair g).pair (.int _ 1)
  have m := (h.sampleCode hp hl).map (f:=fun i => record (q i).val) w.fast
  have e := Small.ofWithin m.count (h.small.add h.data.wid.small)
  exact ⟨m.scatter (.image w.small) e,.scatter e (.image w.small)⟩

end Row
end MSSC.Heavy
