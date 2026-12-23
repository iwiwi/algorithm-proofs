module

public import Convolution.Flow.Index

@[expose] public section
set_option autoImplicit false

/-! Emit one bucket at a time. The total work includes the entire
lookup loop, even when all its requests miss. -/

namespace MSSC.Ready
variable {A I : Type} [Model A] {n s : I → Nat} {x : I → A} {p : I → Probe}
  {D : I → Mask} {a u : I → Pair} {t : I → SplitPlan}

def issue (h : Ready n x p) (hd : Known n x D)
    (he : Fast n x (fun i => (p i).directory (D i))) (ha : Known n x a) (hu : Known n x u) :
    Batch n x (fun i => (p i).issue (D i) (a i) (u i))
      (fun i => ((p i).pickups (D i) (a i) (u i)).length) := by
  let l i := (p i).pickups (D i) (a i) (u i)
  have hl : Fast n x l := he.fst.get (h.request hd (ha.pair hu))
  have hs : ShortRows n l := by
    have hr : ShortRows n (fun i => (p i).thin (D i)) :=
      ((ShortRows.allRight hd.small).filter (fun i => broad (p i).j)).cross (ShortRows.layer h.d.poly _)
    simp only [l,Probe.pickups,Probe.bucket,bins_eq]
    exact hr.filter _
  have hv := (hs.arg x).fst.snd
  have hg := (h.member l).record (hd.member l) (hu.member l) ((ha.fst.member l).pair hv)
  exact (Batch.fast hl).map (f := fun i y => (p i).debit (D i) ((a i,u i),y)) hg.fast

def block (h : Ready n x p) (hd : Known n x D)
    (he : Fast n x (fun i => (p i).directory (D i))) (ha : Known n x a)
    (hot : ∀ i, ((p i).thin (D i)).length ≤ s i)
    (hs : ∀ i, (chosen (p i).d (p i).k (p i).l).length ≤ s i) :
    Feeds n x (fun i => (p i).block (D i) (a i))
      (fun i => (p i).blockCost (D i) (a i)) s := by
  let l i := chosen (p i).d (p i).k (p i).l
  have hl : ShortRows n l := (ShortRows.parts h.d.poly _).filter _
  have hb := (h.member l).issue (hd.member l) (he.member l) (ha.member l) (hl.arg x)
  apply Feeds.flat (xs := l) (f := fun i => (p i).issue (D i) (a i))
    (w := fun i u => ((p i).pickups (D i) (a i) u).length) (Batch.fast he.snd)
  · exact (Feeds.send hb).budget (.refl _ _) (.by_le fun z =>
      Nat.le_trans (Probe.pickups_le ..) (hot z.1))
  · exact .by_le fun _ => Nat.le_add_right _ _
  · exact .by_le hs
  · exact .by_le fun _ => Nat.le_add_left _ _

def flowDebits (h : Ready n x p) (hd : Known n x D)
    (hm : ∀ i, (D i).length = (t i).m) (hj : ∀ i, (p i).j = (t i).B)
    (hs : ∀ i, (p i).d = (t i).d) (hy : ∀ i, (p i).k-(p i).l=(t i).y) :
    Feeds n x (fun i => (p i).debits (D i)) (fun i => (p i).debitBill (D i))
      (fun i => (t i).room) := by
  let y i := (p i).directory (D i)
  let X i := (x i,y i)
  let l i := shortlist (D i) (p i).i (p i).j
  have hr (i : I) : (chosen (p i).d (p i).k (p i).l).length ≤ (t i).room := by
    rw [hs]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (parts_le ..) (t i).partsRoom)
  have hb := ((h.attach y).member l).block (s := fun z => (t z.1).room) ((hd.attach y).member l)
    ((Fast.id (n := n) X).snd.member l) ((ShortRows.shortlist hd.small _ _).arg X)
    (fun z => Probe.thin_bound (hm z.1) (hj z.1) (hs z.1) (hy z.1)) (fun z => hr z.1)
  have hp : Within n (fun i => 3^(D i).length) (fun i => (t i).room) :=
    .by_le fun i => by rw [hm]; exact (t i).prefixRoom
  have hw := (hp.mono (fun i => Nat.pow_le_pow_left (by decide : 2 ≤ 3) (D i).length)).add hp
  refine Feeds.prep (h.directory hd).keep ?_ (.by_le fun _ => Probe.index_le ..)
    (((Within.refl _ _).times 5).mono fun i => Probe.index_space _ (hm i) (hj i) (hs i) (hy i))
  exact (Feeds.flat (xs := l) (s := fun i => (t i).room)
    (f := fun i => (p i).block (D i)) (w := fun i => (p i).blockCost (D i))
    ((hd.shortlist h.i.known h.j.known).attach y) hb
    (.by_le fun _ => Probe.left_le ..) hw (.by_le fun _ => Probe.blocks_le ..)).change
      (fun _ => Probe.split_debits ..)

end MSSC.Ready
