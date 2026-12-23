module

public import Convolution.Join.ReportCost

@[expose] public section
set_option autoImplicit false

/-! Every nonzero address is debited once. Equal displacements from
different addresses are deliberately retained. -/

namespace MSSC

def others (t : Nat) := (cube t).filter fun v => decide (v ≠ zeros t)

@[simp] theorem mem_others {t : Nat} {v : Mask} :
    v ∈ others t ↔ v ∈ cube t ∧ v ≠ zeros t := by simp [others]

theorem others_le (t : Nat) : (others t).length ≤ 2^t :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (length_cube _))

theorem total_others (t : Nat) (f : Mask → Int) :
    total (cube t) f - total (others t) f = f (zeros t) := by
  rw [others,total_filter,← total_sub]
  rw [total_single (nodup_cube _) (zeros_mem t)]
  · simp
  · intro v _ hv; simp [hv]

namespace Probe

def record (j : Probe) (D : Mask) (u a : Pair) : Cell × Int :=
  ((flip D a, cup u.1 u.2), j.weight a u)

def debit (j : Probe) (D : Mask) (a : Link) :=
  j.record D a.1.2 (a.1.1.1,a.2.1.2)
def debits (j : Probe) (D : Mask) := (j.reports D).map (j.debit D)
def ledger (j : Probe) (c : Code) :=
  (others j.t).flatMap fun v => j.debits (shift c v)

variable {j : Probe} {z : Cell} {D : Mask} {c : Code}

theorem block_at (hz : z ∈ j.required) (hd : D.length = j.m)
    {u : Pair} :
    total (rows D.length) (fun p => if keepLeft j.i j.j (imageL D p) && broad j.j p then
      (if j.passes D u p then
        (if (j.debit D (linked D p u)).1 = z then (j.debit D (linked D p u)).2 else 0)
      else 0) else 0) =
      if cup u.1 u.2 = z.2 then j.item [] (flip D z.1) z.1 z.2 u else 0 := by
  obtain ⟨hz,he⟩ := List.mem_filter.mp hz
  obtain ⟨hr,_⟩ := mem_cells.mp hz
  rw [hd,total_single (nodup_rows _) (flip_mem hd hr)]
  · have h₂ := flip_twice hd hr
    by_cases h : cup u.1 u.2 = z.2
    · have hb := eligible_broad he
      simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at he
      have hu := he.1
      by_cases hx : pop (flip D z.1).1 = j.i
      · have keep : (keepLeft j.i j.j (imageL D (flip D z.1)) && broad j.j (flip D z.1)) = true := by
          simp [keepLeft,imageL,receiverUnion,h₂,flip_snd,hx,hu]
          exact hb
        rw [ite_eq_left keep,ite_eq_left h]
        simp only [passes,h₂,h,item,debit,record,linked,imageL,imageR,ite_true]
      · simp [keepLeft,imageL,hx,item,weight,coeff]
    · simp [debit,record,linked,imageL,imageR,h,Prod.ext_iff]
  · intro a hr' ne
    have hn : flip D a ≠ z.1 := fun h => ne (by rw [← h,flip_twice hd hr'])
    simp [debit,record,linked,imageL,imageR,hn,Prod.ext_iff]

theorem debits_at (hz : z ∈ j.required) (hd : D.length = j.m) :
    scatter (j.debits D) z = j.shifted [] D z := by
  have h := mem_cells.mp (List.mem_filter.mp hz).1
  have hm := mem_layer.mpr h.2
  rw [debits,scatter_apply,total_map,report_sum]
  apply Eq.trans (b := total (chosen j.d j.k j.l) (fun u =>
    if cup u.1 u.2 = z.2 then j.item [] (flip D z.1) z.1 z.2 u else 0))
  · exact total_congr fun _ _ => block_at hz hd
  rw [chosen,total_filter,parts,total_flatMap,total_single (nodup_layer ..) hm]
  · apply total_congr
    intro u hu
    by_cases hx : pop u.1 = j.l
    · simp [hx,(cut_of_mem hu).union_eq]
    · simp [hx,item,weight,coeff]
  · intro s _ hs
    exact total_vanish fun u hu => by simp [(cut_of_mem hu).union_eq,hs]

theorem cancel (hc : c.length = j.m) (hz : z ∈ j.required) :
    j.mixture c [] z - scatter (j.ledger c) z = j.wanted z := by
  have h : scatter (j.ledger c) z =
      total (others j.t) (fun v => j.shifted [] (shift c v) z) := by
    rw [ledger,scatter_apply,total_flatMap]
    apply total_congr
    intro v _
    rw [← scatter_apply,debits_at hz ((shift_length ..).trans hc)]
  rw [mixture,h,total_others,shift_zero,hc,zero_term [] (List.mem_filter.mp hz).1]

def ledgerBill (j : Probe) (c : Code) :=
  2^j.t + mass (others j.t) (fun v => j.debitBill (shift c v))

def bill (j : Probe) (c : Code) :=
  j.denseBill c + j.ledgerBill c

theorem length_debits (j : Probe) (D : Mask) :
    (j.debits D).length ≤ j.matchesCost D := by
  rw [debits,List.length_map]; exact report_count ..

theorem length_ledger (j : Probe) (c : Code) :
    (j.ledger c).length ≤ 2^j.t * (3^j.d * 3^c.length) := by
  rw [ledger,length_bind]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (others_le _))
  apply mass_bound
  intro v _
  apply Nat.le_trans (length_debits ..)
  rw [matchesCost]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans (chosen_le j.d j.k j.l) (parts_le j.d j.k)))
  apply mass_bound
  intro u _
  exact Nat.le_trans (hits_le ..) (by rw [shift_length]; exact Nat.le_refl _)

end Probe

variable {A I : Type} [Model A] {n t : I → Nat} {x : I → A} {p : I → Probe}
    {D : I → Mask} {c : I → Code} {u a : I → Pair}

def Param.others (h : Param n x t) :
    Batch n x (fun i => MSSC.others (t i)) (fun i => 2^t i) := by
  let l i := MSSC.cube (t i)
  have h0 := Known.zeros h.fast h.poly
  apply (h.fast.cube h.poly).filter (f := fun i v => decide (v ≠ zeros (t i)))
  exact (((ShortRows.cube h.poly).arg x).eq (h0.member l)).not.change
    fun _ => by simp [ne_eq]

theorem ShortRows.others (ht : Poly n t) : ShortRows n (fun i => MSSC.others (t i)) :=
  (ShortRows.cube ht).filter _

def Ready.record (h : Ready n x p) (hd : Known n x D) (hu : Known n x u) (ha : Known n x a) :
    Known n x (fun i => (p i).record (D i) (u i) (a i)) :=
  ((hd.flip ha).pair (hu.fst.cup hu.snd)).pair
    ((h.coeff ha.fst hu.fst).imul (h.G.read (ha.snd.append hu.snd)))

def Ready.debits (h : Ready n x p) (hd : Known n x D) :
    Certified (Batch n x (fun i => (p i).debits (D i)) (fun i => (p i).debitBill (D i)))
      (ShortRows n (fun i => (p i).debits (D i))) := by
  let l i := (p i).reports (D i)
  obtain ⟨hb,hr⟩ := h.reports hd
  have hv := hr.arg x
  have he := (h.member l).record (hd.member l) hv.fst.snd (hv.fst.fst.fst.pair hv.snd.fst.snd)
  exact ⟨hb.map (f := fun i => (p i).debit (D i)) he.fast, ShortRows.image he.small⟩

def Ready.ledger (h : Ready n x p) (hc : Known n x c) :
    Certified (Work n x (fun i => scatter ((p i).ledger (c i)))
      (fun i => (p i).ledgerBill (c i)))
      (ShortTable n (fun i => scatter ((p i).ledger (c i)))) := by
  let l i := others (p i).t
  let B i := (p i).ledgerBill (c i)
  have hd := (hc.member l).shift ((ShortRows.others h.t.poly).arg x)
  obtain ⟨hb,hr⟩ := (h.member l).debits hd
  have ht := h.t.others.grow (b := B) (.by_le fun _ => Nat.le_add_right _ _)
  let f i v := (p i).debits (shift (c i) v)
  have hv := ht.flat (f := f) (w := fun i v => (p i).debitBill (shift (c i) v)) hb
    (.by_le fun _ => Nat.le_add_left _ _)
  have hs := ShortRows.flat (xs := l) (f := f) (n := n) hr
  have hl : Small n (fun i => ((p i).ledger (c i)).length) :=
    ((Small.pow2 h.t.poly).mul (((Small.const 3).pow h.d.poly).mul
      ((Small.const 3).pow hc.small.length))).le fun _ => Probe.length_ledger ..
  exact ⟨hv.scatter hs hl, .scatter hl hs⟩

/-- A weighted modular equality table with no interference. This deterministic
program uses the rank tag to restrict the enumeration. Singular codes are allowed. -/
def Ready.clean (h : Ready n x p) (hc : Known n x c)
    (len : ∀ i, (c i).length = (p i).m) (ok : ∀ i, (p i).k ≤ (p i).d) :
    Work n x (fun i => (p i).result) (fun i => (p i).bill (c i)) := by
  let l i := (p i).required
  let B i := (p i).bill (c i)
  obtain ⟨hdense,sa⟩ := h.mixtures hc (.nil _) len ok
  obtain ⟨hb,sb⟩ := h.ledger hc
  have ht := hdense.kpair hb (c := B) (.by_le fun _ => Nat.le_add_right _ _)
    (.by_le fun _ => Nat.le_add_left _ _)
  apply ht.save
  let v i := (support (p i).required ((p i).mixture (c i) []),scatter ((p i).ledger (c i)))
  have hv := Fast.id (n := n) (fun i => (x i,v i))
  have hz := h.shortRequired.arg (fun i => (x i,v i))
  have h₁ := (hv.snd.fst.member l).read (sa.pull Sigma.fst) hz
  have h₂ := (hv.snd.snd.member l).read (sb.pull Sigma.fst) hz
  have h₃ : Known (fun z : AtList l => n z.1) (fun z => ((x z.1,v z.1),z.2.val))
      (fun z => (p z.1).wanted z.2.val) := by
    apply (h₁.isub h₂).change
    intro z
    dsimp only [v]
    rw [support_on _ z.2.property]
    exact Probe.cancel (len _) z.2.property
  exact ((h.required.attach v).support h.shortRequired h.base (fun _ => (nodup_cells ..).filter _) h₃).weaken
    fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end MSSC
