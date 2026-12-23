module

public import Convolution.Cover.Charges

@[expose] public section
set_option autoImplicit false

/-! Choosing one mask in h coordinates can inspect every remaining row
for every candidate mask. We charge the resulting 6^h work. -/

namespace MSSC.Specified
variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {D : I → Mask} {f : I → Block}
  {U : I → List Pair} {r : I → Pair}

def shape (h : Specified n x f) (hr : Known n x r) :
    Fast n x (fun i => (f i).shape (r i)) :=
  (hr.fst.pop.eq h.a.known).and (hr.snd.pop.eq h.b.known)

def targets (h : Specified n x f) :
    Batch n x (fun i => (f i).targets) (fun i => 3^(f i).n) :=
  (h.N.fast.rows h.N.poly).filter (f := fun i => (f i).shape)
    ((h.member _).shape ((ShortRows.rows h.N.poly).arg x))

def accepts (h : Specified n x f) (ha : Known n x D) (hr : Known n x r) :
    Fast n x (fun i => (f i).accepts (D i) (r i)) :=
  ((ha.meet hr.fst).pop.eq h.X.known).and ((ha.meet hr.snd).pop.eq h.Y.known)

theorem short (h : Specified n x f) (v : ∀ i, (U i).Sublist (f i).targets) :
    ShortRows n U := by
  have a := (ShortRows.rows h.N.poly).filter (fun i => (f i).shape)
  exact Small.reindex a (fun p : AtList U => ⟨p.1,p.2.val,(v _).subset p.2.property⟩)

def remain (h : Specified n x f) (u : Fast n x U) (v : ∀ i, (U i).Sublist (f i).targets)
    (ha : Known n x D) :
    Batch n x (fun i => (f i).remain (U i) (D i)) (fun i => 3^(f i).n) := by
  have b := (Batch.fast u).grow (h.targets.count.mono fun i => (v i).length_le)
  exact b.filter (f := fun i r => !(f i).accepts (D i) r)
    ((h.member U).accepts (ha.member U) ((h.short v).arg x)).not

def penalty (h : Specified n x f) (u : Fast n x U) (v : ∀ i, (U i).Sublist (f i).targets)
    (ha : Known n x D) :
    Certified (Work n x (fun i => (f i).penalty (U i) (D i)) (fun i => 3^(f i).n))
      (Small n (fun i => (f i).penalty (U i) (D i))) := by
  have b := h.remain u v ha
  exact ⟨b.code.thenDo ((Work.length _).budget (b.count.add ((Poly.const 1).within _))),
    Small.ofWithin b.count (h.N.power 3).small⟩

def pick (h : Specified n x f) (u : Fast n x U)
    (v : ∀ i, (U i).Sublist (f i).targets) :
    Work n x (fun i => (f i).pick (U i)) (fun i => 6^(f i).n) := by
  let l i := layer (f i).n (f i).d
  have hs := ShortRows.layer h.N.poly (fun i => (f i).d)
  have ha := (layer_work h.N h.dSize.known).grow (b := fun i => 6^(f i).n)
    (.by_le fun _ => Nat.pow_le_pow_left (by decide) _)
  obtain ⟨hw,sw⟩ := (h.member l).penalty (u.member _) (fun z => v z.1) (hs.arg x)
  apply ha.minimize (f := fun i => (f i).penalty (U i)) (c := fun i => 3^(f i).n)
    hs (h.N.power 6).small (.nil _) hw sw
  exact .by_le fun _ => Nat.le_trans (Nat.mul_le_mul_right _ (layer_le ..))
    (Nat.le_of_eq (Nat.mul_pow 2 3 _).symm)

def advance (h : Specified n x f) {s : I → List Pair × List Mask} (u : Fast n x s)
    (v : ∀ i, (s i).1.Sublist (f i).targets) (hf : ∀ i, 0 < (f i).freq) :
    Work n x (fun i => (f i).advance (s i)) (fun i => 6^(f i).n) := by
  let d i := (f i).pick (s i).1
  apply (h.pick u.fst v).save
  have ha := (Fast.id (n := n) (fun i => (x i,d i))).snd
  have hd := ha.see (Small.bools (h.N.poly.mono fun i =>
    Nat.le_of_eq (mem_layer.mp ((f i).pick_mem (hf i) (s i).1)).1))
  have g := (h.attach d).remain (u.fst.attach d) v hd
  exact (g.code.weaken (fun _ => Nat.pow_le_pow_left (by decide) _)).both
    ((ha.cons (u.snd.attach d)).work _)

end MSSC.Specified
