module

public import Convolution.Peak.Convert

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Charge all masks, orders and rank classes, including repetitions. -/

namespace MSSC

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Query} {t : I → Profile}

def TablesIn.peakCollect (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Planned n x t) :
    let y i := (q i).collect (t i)
    Certified (ScheduledList n (fun i => pace (t i).n) x y (fun i => peakRate (t i).n))
      (ShortRows n y) := by
  let l i := (t i).masks
  let f i := (q i).perMask (t i)
  obtain ⟨hv,hs⟩ := (h.member l).peakPerMask (fun i => hq i.1) (ht.member l)
    (ht.masksShort.arg x) (fun i => i.2.property)
  have he := (ht.masksPeak.schedule (fun i => pace (t i).n)).serialFlat
    (f := f) (d := fun i => 2^(t i).n) hv hs
    (fun _ _ _ => by simp [f,Query.perMask]) ht.copyWork ht.copySpace
  exact ⟨he,ShortRows.flat (xs := l) (f := f) hs⟩

def TablesIn.peakResult (h : TablesIn n x q) (hq : ∀ i, (q i).bounded) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => (q i).result) (fun i => peakRate (q i).n))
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
  have packhb := (h.member l).peakCollect (fun i => hq i.1) ht
  have hb := packhb.1
  have sb := packhb.2
  have he := (Batch.range hd.known).grow (b := fun i => peakRate (q i).n) (hd.poly.within _)
  have hp : Batch n x l (fun i => peakRate (q i).n) := he.cross he (by
    simp only [List.length_range]; exact (hd.poly.mul hd.poly).within _)
  have hdim : (fun p : AtList l => ((q p.1).profile p.2.val).n) =
      (fun p : AtList l => (q p.1).n) := funext fun _ => Query.profile_dim ..
  change ScheduledList _ (fun p : AtList l => pace (((q p.1).profile p.2.val).n)) _ _
    (fun p : AtList l => peakRate (((q p.1).profile p.2.val).n)) at hb
  rw [show (fun p : AtList l => pace (((q p.1).profile p.2.val).n)) = _ from
        congrArg (fun g => fun p => pace (g p)) hdim,
      show (fun p : AtList l => peakRate (((q p.1).profile p.2.val).n)) = _ from
        congrArg (fun g => fun p => peakRate (g p)) hdim] at hb
  have hc := (hp.schedule (fun i => pace (q i).n)).flatPoly (f := f) hl hb
  have hs := ShortRows.flat (xs := l) (f := f) sb
  exact hc.scatterPair hs (peak_small h.N.poly)

end MSSC
