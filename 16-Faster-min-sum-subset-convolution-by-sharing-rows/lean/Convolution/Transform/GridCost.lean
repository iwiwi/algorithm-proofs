module

public import Convolution.Transform.Combine

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Materializing both transform inputs, reducing the recovered row
coefficients, and directly multiplying at the bottom of the recursion. -/

namespace MSSC.Shifts
variable {A I : Type} [Model A] {n h m l d s : I → Nat} {x : I → A}
    {f g : I → Nat → Int} {v : I → Grid}

theorem padded_short (h l : I → Nat) (sf : ShortTable n f) :
    ShortTable n (fun i => padded (h i) (l i) (f i)) := by
  obtain ⟨u,hu,fu⟩ := sf.cap
  apply ShortTable.ofBound (Small.pow2 hu)
  intro i
  apply array_bound
  intro j _ t _
  unfold block
  split
  · exact fu _ _
  · exact Nat.zero_le _

def pad_work (hh : Known n x h) (hl : Known n x l) (hf : Fast n x f) (sf : ShortTable n f)
    (ph : ∀ i, 0<h i) (pl : ∀ i, 0<l i) :
    Work n x (fun i => padded (h i) (l i) (f i)) (fun i => h i*(2*(2*l i))) := by
  let L i := grid (h i) (2*(2*l i))
  have w := (Known.nat _ 2).mul ((Known.nat _ 2).mul hl)
  have z := (short_grid hh.small w.small).arg x
  have le := hl.member L
  have a := (hf.member L).read (sf.pull Sigma.fst) ((z.fst.mul le).add z.snd)
  apply materialize hh w ph (fun i => by have := pl i; omega)
  apply (Known.choose (le.le z.snd) (.int _ 0) a).change
  intro p
  simp only [block,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

def spectrum_work (hd : Fast n x d) (pd : Poly n d) (hl : Known n x l) (hs : Known n x s)
    (hf : Fast n x f) (sf : ShortTable n f)
    (pl : ∀ i, 0<l i) (eq : ∀ i, 2^d i*s i = 2*(2*l i)) :
    Work n x (fun i => spectrum (2^d i) (l i) (s i) (f i)) (fun i => 2^d i*(2*(2*l i))) := by
  have w := (Known.nat _ 2).mul ((Known.nat _ 2).mul hl)
  apply (pad_work (Known.power2 hd pd) hl hf sf (fun _ => Nat.pow_pos (by decide)) pl).save
  exact transform_work (hd.attach _) pd (w.attach _) (hs.attach _) (Fast.id _).snd
    (padded_short _ _ sf) (fun i => by have := pl i; omega) eq

theorem spectrum_short (pd : Poly n d) (l s : I → Nat) (sf : ShortTable n f) :
    ShortTable n (fun i => spectrum (2^d i) (l i) (s i) (f i)) :=
  short_transform pd _ _ (padded_short _ _ sf)

def decode_work (hh : Known n x h) (hl : Known n x l) (hv : Fast n x v) (sv : ShortTable n v)
    (ph : ∀ i, 0<h i) (pl : ∀ i, 0<l i) :
    Work n x (fun i => decode (h i) (l i) (v i)) (fun i => h i*(2*l i)) := by
  let L i := grid (h i) (2*l i)
  have w := (Known.nat _ 2).mul hl
  have z := (short_grid hh.small w.small).arg x
  have a := hh.member L
  have b := hl.member L
  have r := (a.sub z.fst).mod a (fun _ => ph _)
  have p := (hv.member L).read (sv.pull Sigma.fst) (r.pair z.snd)
  have q := (hv.member L).read (sv.pull Sigma.fst) (r.pair (z.snd.add (w.member L)))
  have key := ((z.fst.mul b).add z.snd).mod (a.mul b) (fun _ => Nat.mul_pos (ph _) (pl _))
  have y := (p.isub q).idiv a.cast
  have hx := grid_work hh w ph (fun _ => Nat.mul_pos (by decide) (pl _))
  apply (hx.spread (k := fun i (j : Nat × Nat) => (j.1*l i+j.2)%(h i*l i))
    (w := fun i (j : Nat × Nat) => read (h i) (l i) (line (v i)) j.1 j.2) (hh.small.mul w.small) key y).change
  intro i; funext t
  rw [scatter_apply,total_map,grid,total_cross]
  rfl

def direct (hm : Known n x m) (hf : Fast n x f) (hg : Fast n x g)
    (sf : ShortTable n f) (sg : ShortTable n g) (pm : ∀ i, 0 < m i) :
    Work n x (fun i => cyclic (m i) (f i) (g i)) (fun i => m i*m i) := by
  let L i := grid (m i) (m i)
  have z := (short_grid hm.small hm.small).arg x
  have p := (hf.member L).read (sf.pull Sigma.fst) z.fst
  have q := (hg.member L).read (sg.pull Sigma.fst) z.snd
  have key := (z.fst.add z.snd).mod (hm.member L) (fun _ => pm _)
  apply ((grid_work hm hm pm pm).spread (k := fun i (j : Nat × Nat) => (j.1+j.2)%m i)
    (w := fun i (j : Nat × Nat) => f i j.1 * g i j.2) (hm.small.mul hm.small) key (p.imul q)).change
  intro i; funext t
  rw [scatter_apply,total_map,grid,total_cross]
  rfl

end MSSC.Shifts
