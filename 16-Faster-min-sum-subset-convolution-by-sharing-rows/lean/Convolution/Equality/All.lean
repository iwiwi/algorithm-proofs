module

public import Convolution.Equality.Convert

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Charge all masks, orders and rank classes, including repetitions. -/

namespace MSSC

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Query} {t : I → Profile}

def TablesIn.collect (h : TablesIn n x q) (hq : ∀ i, (q i).bounded) (ht : Planned n x t) :
    let y i := (q i).collect (t i)
    Certified (Batch n x y (fun i => rate (t i).n)) (ShortRows n y) := by
  let l i := (t i).masks
  let f i := (q i).perMask (t i)
  have packhv := (h.member l).perMask (fun i => hq i.1) (ht.member l) (ht.masksShort.arg x)
    (fun i => i.2.property)
  have hv := packhv.1
  have hs := packhv.2
  have hw : Within n (fun i => mass (l i) (fun _ => chartRate (t i))) (fun i => rate (t i).n) := by
    simp only [mass_const,l]
    exact ht.within
  exact ⟨ht.masks.flat (f := f) (w := fun i _ => chartRate (t i)) hv hw,
    ShortRows.flat (xs := l) (f := f) hs⟩

def Param.minimum {a b : I → Nat} (h : Param n x a) (g : Param n x b) :
    Param n x (fun i => min (a i) (b i)) :=
  ⟨(h.known.min g.known).fast,h.poly.mono fun _ => Nat.min_le_left ..⟩

def TablesIn.result (h : TablesIn n x q) (hq : ∀ i, (q i).bounded) :
    Certified (Work n x (fun i => (q i).result) (fun i => rate (q i).n))
      (ShortTable n (fun i => (q i).result)) := by
  let l i := (q i).ranks
  let f i w := (q i).collect ((q i).profile w)
  have hd := h.N.add (.const _ 1)
  have hl : Poly n (fun i => (l i).length) := by
    simp only [l,Query.ranks,length_cross,List.length_range]
    exact hd.poly.mul hd.poly
  let N (p : AtList l) := n p.1
  let X (p : AtList l) := (x p.1,p.2.val)
  have hu : Param N X (fun p => p.2.val.1) :=
    ⟨(Fast.id _).snd.fst,(h.N.poly.reindex Sigma.fst).mono fun p =>
      Nat.le_of_lt_succ (List.mem_range.mp (mem_cross.mp p.2.property).1)⟩
  have hv : Param N X (fun p => p.2.val.2) :=
    ⟨(Fast.id _).snd.snd,(h.N.poly.reindex Sigma.fst).mono fun p =>
      Nat.le_of_lt_succ (List.mem_range.mp (mem_cross.mp p.2.property).2)⟩
  have hn := h.N.member l
  have b := hv.minimum hn
  have a := hu.minimum (b.minimum (hn.sub b))
  have ht : Planned N X (fun p => (q p.1).profile p.2.val) := ⟨a,b,hn.sub (a.add b)⟩
  have packhb := (h.member l).collect (fun i => hq i.1) ht
  have hb := packhb.1
  have sb := packhb.2
  have he := (Batch.range hd.known).grow (b := fun i => rate (q i).n) (hd.poly.within _)
  have hp : Batch n x l (fun i => rate (q i).n) := he.cross he (by
    simp only [List.length_range]; exact (hd.poly.mul hd.poly).within _)
  have hc := hp.flatPoly (f := f) hl (hb.grow (.by_le fun p => by rw [Query.profile_dim]; exact Nat.le_refl _))
  have hs := ShortRows.flat (xs := l) (f := f) sb
  exact hc.scatterPair hs (rate_small h.N.poly)

/-- A separate all-target equality decision bound. Counts may include repetitions. -/
def query_work :
    Work (fun q : {q : Query // q.bounded} => q.val.n + q.val.b)
      (fun q => q.val.data) (fun q => q.val.result) (fun q => rate q.val.n) := by
  let N := fun q : {q : Query // q.bounded} => q.val.n + q.val.b
  have h := Fast.id (n := N) (fun q => q.val.data)
  have hn : Poly N (fun q => q.val.n) := (Poly.base N).mono fun _ => Nat.le_add_right _ _
  have hb : Poly N (fun q => q.val.b) := (Poly.base N).mono fun _ => Nat.le_add_left _ _
  have hs := Small.pow2 hb
  have hp : TablesIn N (fun q => q.val.data) (fun q => q.val) :=
    ⟨⟨h.fst,hn⟩,⟨h.snd.fst,hb⟩,
      ⟨h.snd.snd.fst,.ofBound hs (fun q a => (q.property a).1)⟩,
      ⟨h.snd.snd.snd.fst,.ofBound hs (fun q a => (q.property a).2.1)⟩,
      ⟨h.snd.snd.snd.snd,.ofBound hs (fun q a => (q.property a).2.2)⟩⟩
  exact (hp.result (fun q => q.property)).1

end MSSC
