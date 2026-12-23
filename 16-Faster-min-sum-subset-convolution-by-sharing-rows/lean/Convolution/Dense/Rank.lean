module

public import Convolution.SumTables

@[expose] public section
set_option autoImplicit false

/-! The rank filters are applied to inputs. The entire union table survives
until the inverse (subtraction) steps have completed. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B]

omit [Model A] in
theorem total_select {l r : List A} (hl : l.Nodup) (hr : r.Nodup)
    (p : A → Prop) [∀ a, Decidable (p a)] (h : ∀ a, a ∈ r ↔ a ∈ l ∧ p a) (f : A → Int) :
    total l (fun a => if p a then f a else 0) = total r f := by
  let q := fun a => decide (p a)
  have hp : (l.filter q).Perm r := by
    apply (List.perm_ext_iff_of_nodup (hl.filter q) hr).mpr
    intro a
    simp [h,q]
  simpa [q,total_filter] using total_perm hp f

def band (r : Nat) (f : Matrix) (z : Point) := if pop z.1 = r then f z else 0

def ranked (d m k : Nat) (f g : Matrix) (z : Point) :=
  total (List.range (k+1)) (fun r => hull d m (band r f) (band (k-r) g) z)

theorem cyclic_band (m : Nat) (f g : Matrix) (a b : Mask) (r t j : Nat) :
    cyclic m (line (band r f) a) (line (band t g) b) j =
      if pop a = r ∧ pop b = t then cyclic m (line f a) (line g b) j else 0 := by
  by_cases h : pop a = r <;> by_cases q : pop b = t <;> simp [h,q,cyclic,line,band]

theorem rank_pair (m k : Nat) (f g : Matrix) (a b : Mask) (z : Point) :
    total (List.range (k+1)) (fun r =>
      if cup a b = z.1 then
        cyclic m (line (band r f) a) (line (band (k-r) g) b) z.2 else 0) =
    if cup a b = z.1 ∧ pop a + pop b = k then cyclic m (line f a) (line g b) z.2 else 0 := by
  by_cases e : cup a b = z.1 ∧ pop a + pop b = k
  · rw [ite_eq_left e]
    rw [total_single List.nodup_range (List.mem_range.mpr (show pop a < k+1 by omega))]
    · simp [cyclic_band,e.1,show k-pop a = pop b by omega]
    · intro r _ hr; simp [cyclic_band,Ne.symm hr]
  · rw [ite_eq_right e]
    apply total_vanish
    intro r hr
    have := List.mem_range.mp hr
    rw [cyclic_band]
    split
    · rw [ite_eq_right (by grind)]
    · rfl

theorem ranked_eq {d k : Nat} (m : Nat) (f g : Matrix) {s : Mask} (hs : s.length = d)
    (hk : pop s = k) (r : Nat) :
    ranked d m k f g (s,r) =
      total (splits s) (fun a => cyclic m (line f a.1) (line g a.2) r) := by
  unfold ranked hull
  rw [total_rectangle]
  apply Eq.trans (b := total (cross (cube d) (cube d)) (fun a =>
    if cup a.1 a.2 = s ∧ pop a.1 + pop a.2 = k then cyclic m (line f a.1) (line g a.2) r else 0))
  · rw [total_cross]; exact total_congr fun a _ => total_congr fun b _ => rank_pair m k f g a b (s,r)
  apply total_select (nodup_cross (nodup_cube _) (nodup_cube _)) (nodup_splits s)
    (fun a => cup a.1 a.2 = s ∧ pop a.1 + pop a.2 = k)
  rintro ⟨u,v⟩
  simp only [mem_splits,mem_cross,mem_cube]
  constructor
  · intro h
    exact ⟨⟨h.len.1.trans hs,h.len.2.trans hs⟩,h.union_eq,h.ranks.trans hk⟩
  · rintro ⟨⟨hu,hv⟩,h₁,h₂⟩
    rw [← h₁]
    exact Cut.of_ranks (hu.trans hv.symm) (by rw [h₁,hk,h₂])

variable {n d p k j : I → Nat} {x : I → A} {f g : I → Matrix}

theorem band_short (j : I → Nat) (sf : ShortTable n f) :
    ShortTable n (fun i => band (j i) (f i)) := by
  obtain ⟨u,hu,fu⟩ := sf.cap
  apply ShortTable.ofBound (Small.pow2 hu)
  intro i z
  unfold band
  split
  · exact fu i z
  · exact Nat.zero_le _

def band_work (hd : Fast n x d) (pd : Poly n d) (hp : Fast n x p) (pp : Poly n p)
    (hj : Known n x j) (af : Fast n x f) (sf : ShortTable n f) :
    Work n x (fun i => support (grid (d i) (2^p i)) (band (j i) (f i)))
      (fun i => area (d i) (p i)) := by
  let l i := grid (d i) (2^p i)
  have hs := ShortRows.grid pd (Small.pow2 pp)
  apply (grid_work hd pd hp pp).support hs (area_small pd pp) (fun _ => nodup_grid ..)
  have hv := hs.arg x
  have ha := (af.member l).read (sf.pull Sigma.fst) hv
  exact (Known.choose (hv.fst.pop.eq (hj.member l)) ha (.int _ 0)).change
    (fun i => by simp [band])

def piece_work
    (hd : Fast n x d) (pd : Poly n d) (hp : Fast n x p) (pp : Poly n p)
    (hj : Known n x j) (hk : Known n x k)
    (af : Fast n x f) (ag : Fast n x g) (sf : ShortTable n f) (sg : ShortTable n g) :
    Work n x (fun i => hull (d i) (2^p i) (band (j i) (f i)) (band (k i-j i) (g i)))
      (fun i => area (d i) (p i)) := by
  let l i := grid (d i) (2^p i)
  have hf := band_work hd pd hp pp hj af sf
  have hg := band_work hd pd hp pp (hk.sub hj) ag sg
  apply (hf.both hg).save
  apply (hull_work (hd.attach _) pd (hp.attach _) pp
    (Fast.id _).snd.fst (Fast.id _).snd.snd
    ((band_short j sf).wrap l) ((band_short (fun i => k i-j i) sg).wrap l)).change
  exact fun _ => hull_congr (fun _ hz => support_on _ hz) (fun _ hz => support_on _ hz)

theorem ranked_short (pd : Poly n d) (pp : Poly n p) (pk : Poly n k)
    (sf : ShortTable n f) (sg : ShortTable n g) :
    ShortTable n (fun i => ranked (d i) (2^p i) (k i) (f i) (g i)) := by
  let l i := List.range (k i+1)
  apply ShortTable.total (xs := l) (f := fun i j => hull (d i) (2^p i)
    (band j (f i)) (band (k i-j) (g i))) (by simpa [l] using (pk.add (.const 1)).small)
  exact hull_short (pd.reindex Sigma.fst) (Small.pow2 (pp.reindex Sigma.fst))
    (band_short _ (sf.pull Sigma.fst)) (band_short _ (sg.pull Sigma.fst))

/-- Fixed output rank, all subsets and all cyclic residues. -/
def ranked_work
    (hd : Fast n x d) (pd : Poly n d) (hp : Fast n x p) (pp : Poly n p)
    (hk : Fast n x k) (pk : Poly n k)
    (af : Fast n x f) (ag : Fast n x g) (sf : ShortTable n f) (sg : ShortTable n g) :
    Work n x (fun i => ranked (d i) (2^p i) (k i) (f i) (g i))
      (fun i => area (d i) (p i)) := by
  let l i := List.range (k i+1)
  have hl := (hk.nat pk).add (.nat _ 1)
  have hlen : Poly n (fun i => (l i).length) := by simpa [l] using pk.add (.const 1)
  have h := (Batch.range hl).grow (b := fun i => area (d i) (p i))
    ((pk.add (.const 1)).within _)
  have hr := piece_work (hd.member l) (pd.reindex Sigma.fst) (hp.member l)
    (pp.reindex Sigma.fst) hl.indices ((hk.nat pk).member l) (af.member l) (ag.member l)
    (sf.pull Sigma.fst) (sg.pull Sigma.fst)
  apply h.sumTables (f := fun i j => hull (d i) (2^p i)
    (band j (f i)) (band (k i-j) (g i))) hlen (area_small pd pp)
    (grid_work hd pd hp pp) (ShortRows.grid pd (Small.pow2 pp)) (fun _ => nodup_grid ..) hr
  · exact hull_short (pd.reindex Sigma.fst) (Small.pow2 (pp.reindex Sigma.fst))
      (band_short _ (sf.pull Sigma.fst)) (band_short _ (sg.pull Sigma.fst))
  · exact fun _ _ _ _ hz => hull_off (Nat.pow_pos (by decide)) _ _ hz

end MSSC
