module

public import Convolution.Share.Product

@[expose] public section
set_option autoImplicit false

/-! Work to materialize and read all shared cyclic products. -/

namespace MSSC

variable {A B I : Type} [Model A] [Model B] {n b : I → Nat} {x : I → A} {p : I → Probe}
  {c : I → Code} {w : I → Weights} {r : I → Pair} {s : I → Mask}

omit [Model B] in
theorem ShortTable.on [DecidableEq B] {l : I → List B} {f : I → B → Int}
    (h : Small (fun z : AtList l => n z.1) (fun z => f z.1 z.2.val)) :
    ShortTable n (fun i => support (l i) (f i)) := by
  obtain ⟨u,hu⟩ := h
  apply ShortTable.ofBound (Small.pow2 (((Poly.base n).add (.const 2)).pow u))
  intro i z
  unfold support
  split
  · rename_i hz
    exact Nat.le_trans (bits_pow_bound _) (Nat.pow_le_pow_right (by decide) (hu ⟨i,z,hz⟩))
  · exact Nat.zero_le _

def Batch.scatterPair [Sized B] [DecidableEq B] {l : I → List (B × Int)}
    (h : Batch n x l b) (hs : ShortRows n l) (hb : Small n b) :
    Certified (Work n x (fun i => MSSC.scatter (l i)) b)
      (ShortTable n (fun i => MSSC.scatter (l i))) :=
  ⟨h.scatter hs (Small.ofWithin h.count hb),.scatter (Small.ofWithin h.count hb) hs⟩

def Ready.target (h : Ready n x p) (hw : Known n x w) (hr : Known n x r)
    (hs : Known n x s) :
    Known n x (fun i => (p i).target (w i) (r i) (s i)) :=
  h.modulus.res (((h.Z.read ((hr.fst.cup hr.snd).append hs)).iadd
    (hw.phase hr.fst)).isub h.e) (fun _ => Probe.pos _)

def Ready.coeff (h : Ready n x p) {a u : I → Mask} (ha : Known n x a) (hu : Known n x u) :
    Known n x (fun i => (p i).coeff (a i) (u i)) :=
  Known.choose ((ha.pop.eq h.i.known).and (hu.pop.eq h.l.known))
    (h.F.read (ha.append hu)) (.int _ 0)

def Ready.leftEntry (h : Ready n x p) (hc : Known n x c) (hw : Known n x w)
    (hr : Known n x r) {u : I → Pair} (hu : Known n x u) :
    Known n x (fun i => (p i).leftEntry (c i) (w i) (r i) (u i)) := by
  have ha := hc.move hu.snd hr
  have key := ha.fst.append hu.fst
  have he := h.modulus.res ((h.X.read key).iadd (hw.phase ha.fst)) (fun _ => Probe.pos _)
  exact (hu.fst.pair he).pair (h.coeff ha.fst hu.fst)

def Ready.rightEntry (h : Ready n x p) (hr : Known n x r) (hs : Known n x s) :
    Known n x (fun i => (p i).rightEntry (r i) (s i)) := by
  have key := hr.snd.append hs
  exact (hs.pair (h.modulus.res (h.Y.read key) (fun _ => Probe.pos _))).pair (h.G.read key)

def Ready.leftKeys (h : Ready n x p) :
    Batch n x (fun i => (p i).leftKeys) (fun i => (p i).cost) := by
  have a (j : Probe) : 2^j.d ≤ j.cost :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ j.pos) (j.cost_ge)
  apply ((h.d.fast.cube h.d.poly).grow (.by_le fun _ => a _)).cross
    ((h.t.fast.cube h.t.poly).grow (.by_le fun _ => Probe.addr_cost _))
  apply Within.by_le
  intro i; rw [length_cube,length_cube]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (p i).width_ge) ((p i).cost_ge)

def Ready.left (h : Ready n x p) (hc : Known n x c) (hw : Known n x w)
    (hr : Known n x r) :
    Certified (Work n x (fun i => (p i).left (c i) (w i) (r i)) (fun i => (p i).cost))
      (ShortTable n (fun i => (p i).left (c i) (w i) (r i))) := by
  let l i := (p i).leftKeys
  have hs : ShortRows n l := (ShortRows.cube h.d.poly).cross (ShortRows.cube h.t.poly)
  have hv := (h.member l).leftEntry (hc.member l) (hw.member l) (hr.member l) (hs.arg x)
  have hb := h.leftKeys.map (f := fun i => (p i).leftEntry (c i) (w i) (r i)) hv.fast
  exact hb.scatterPair (.image hv.small) h.cost

def Ready.right (h : Ready n x p) (hr : Known n x r) :
    Certified (Work n x (fun i => (p i).right (r i)) (fun i => (p i).cost))
      (ShortTable n (fun i => (p i).right (r i))) := by
  let l i := cube (p i).d
  have hv := (h.member l).rightEntry (hr.member l) ((ShortRows.cube h.d.poly).arg x)
  have hv' := (h.d.fast.cube h.d.poly).map (f := fun i => (p i).rightEntry (r i)) hv.fast
  have hb := hv'.grow (b := fun i => (p i).cost) (.by_le fun i =>
    Nat.le_trans (Nat.le_mul_of_pos_right _ (p i).pos) ((p i).cost_ge))
  exact hb.scatterPair (.image hv.small) h.cost

def Ready.product (h : Ready n x p) (hc : Known n x c) (hw : Known n x w)
    (hr : Known n x r) :
    Certified (Work n x (fun i => (p i).product (c i) (w i) (r i)) (fun i => (p i).cost))
      (ShortTable n (fun i => (p i).product (c i) (w i) (r i))) := by
  obtain ⟨hf,sf⟩ := h.left hc hw hr
  obtain ⟨hg,sg⟩ := h.right hr
  refine ⟨(hf.both hg).save ?_, ranked_short h.d.poly h.width.poly h.k.poly sf sg⟩
  exact ranked_work (h.d.fast.attach _) h.d.poly (h.width.fast.attach _) h.width.poly
    (h.k.fast.attach _) h.k.poly (Fast.id _).snd.fst (Fast.id _).snd.snd sf sg

def Probe.denseBill (j : Probe) (c : Code) :=
  j.base + (selected j.m j.j j.t c).length * j.cost

def Probe.bag (j : Probe) (c : Code) (w : Weights) :=
  delivery j.m j.j j.t c (j.product c w)

theorem Probe.delivered {j : Probe} {c : Code} {r : Pair} (w : Weights)
    (hc : c.length = j.m) (hr : r ∈ rows j.m) (hb : broad j.j r) :
    (j.bag c w r).headD (fun _ => 0) = j.product c w r :=
  MSSC.delivered _ _ hc hr hb (fun u _ _ hv => product_same _ _ _ u hv)

def Ready.deliver (h : Ready n x p) (hc : Known n x c) (hw : Known n x w)
    (len : ∀ i, (c i).length = (p i).m) (ok : ∀ i, (p i).k ≤ (p i).d) :
    Work n x (fun i => (p i).bag (c i) (w i)) (fun i => (p i).denseBill (c i)) := by
  let l i := selected (p i).m (p i).j (p i).t (c i)
  have hs : ShortRows n l := .selected h.m.poly _ _ _
  have hv := ((h.member l).product (hc.member l) (hw.member l) (hs.arg x)).1
  apply (delivery_work (f := fun i => (p i).product (c i) (w i))
    (b := fun i => (p i).cost) h.j.known h.m.fast h.m.poly hc len h.t.fast h.t.poly
      (fun _ => Probe.addr_cost _) hv).weaken
  exact fun i => Nat.add_le_add_right ((p i).scan_le (ok i)) _

def Ready.mixtures (h : Ready n x p) (hc : Known n x c) (hw : Known n x w)
    (len : ∀ i, (c i).length = (p i).m) (ok : ∀ i, (p i).k ≤ (p i).d) :
    Certified (Work n x (fun i => support (p i).required ((p i).mixture (c i) (w i)))
      (fun i => (p i).denseBill (c i)))
      (ShortTable n (fun i => support (p i).required ((p i).mixture (c i) (w i)))) := by
  let l i := (p i).required
  let y i := (p i).bag (c i) (w i)
  let X i := (x i, y i)
  have hv := h.shortRequired.arg X
  have hp := (h.attach y).member l
  have hs := ((hp.product ((hc.attach y).member l) ((hw.attach y).member l) hv.fst)).2
  have ht := hp.target ((hw.attach y).member l) hv.fst hv.snd
  have hy : Fast n X y := (Fast.id _).snd
  have hu := (((hy.member l).get hv.fst).head (Fast.zeroTable _ (B := Point))).change
    (fun z => Probe.delivered (w z.1) (len z.1) (mem_cells.mp (List.mem_filter.mp z.2.property).1).1
      (eligible_broad (List.mem_filter.mp z.2.property).2))
  have he := (hu.read hs (hv.snd.pair ht)).change
    (fun z => Probe.product_eq _ _ _ (List.mem_filter.mp z.2.property).1)
  refine ⟨(h.deliver hc hw len ok).save ?_, .on he.small⟩
  exact ((h.required.attach y).support h.shortRequired h.base (fun _ => (nodup_cells ..).filter _) he).weaken
    fun _ => Nat.le_add_right _ _

end MSSC
