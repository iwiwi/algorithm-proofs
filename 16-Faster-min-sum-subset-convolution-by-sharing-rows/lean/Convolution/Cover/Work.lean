module

public import Convolution.Cover.Decision

@[expose] public section
set_option autoImplicit false

/-! The cover schedule may be exponentially long. Multiply by the actual
iteration bound and charge the bit lengths of its loop counters. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n b r : I → Nat} {x : I → A} {f : I → Block}
  {t : I → Profile}

def Work.repeatCost (s : I → Nat → B) (hr : Known n x r)
    (pr : ∀ i, 0 < r i) (pb : ∀ i, 0 < b i)
    (h0 : Work n x (fun i => s i 0) b)
    (body : Work (fun p : Tick r => n p.1) (fun p => (x p.1,p.2.val,s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1)) (fun p => b p.1)) :
    Work n x (fun i => s i (r i)) (fun i => r i * b i) := by
  have hz := (Work.id (n := n) x).kpair
    ((hr.fast.work b).kpair h0 (.refl _ _) (.refl _ _)) ((Poly.const 1).within b) (.refl _ _)
  apply (hz.budget (Within.by_le (b := fun i => r i * b i) fun i => Nat.le_mul_of_pos_left _ (pr i))).thenDo
  apply (Work.loop (s := s) (t := fun i _ => b i) body).budget
  apply Within.ofFactor (hr.small.bits_nat.add (.const 1))
  intro i
  calc
    _ ≤ (List.range (r i)).length * ((bits (r i)+1)*b i) := by
      apply mass_bound
      intro j hj
      have hu := Nat.le_trans (bits_mono (Nat.le_of_lt (List.mem_range.mp hj)))
        (Nat.le_mul_of_pos_right _ (pb i))
      rw [Nat.add_mul,Nat.one_mul]
      omega
    _ = (bits (r i)+1)*(r i*b i) := by rw [List.length_range,Nat.mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem Specified.shortFamily (h : Specified n x f) (hf : ∀ i, 0 < (f i).freq) :
    ShortRows n (fun i => (f i).family) :=
  Small.bools ((h.N.poly.reindex Sigma.fst).mono fun p => Nat.le_of_eq
    (mem_layer.mp ((f p.1).valid_mask (hf p.1) p.2.property)).1)

def Specified.family (h : Specified n x f) (hf : ∀ i, 0 < (f i).freq) :
    Batch n x (fun i => (f i).family) (fun i => (f i).copies * 6^(f i).n) := by
  refine ⟨?_,.by_le fun i => ?_⟩
  · have h0 := (h.targets.code.weaken (b := fun i => 6^(f i).n)
      (fun _ => Nat.pow_le_pow_left (by decide) _)).both ((Fast.nil _ Mask).work _)
    have he := Work.repeatCost (fun i => (f i).schedule) h.copies (fun i => (f i).copies_pos)
      (fun _ => Nat.pow_pos (by decide)) h0
    exact (he (((h.pull Sigma.fst).attach _).advance (Fast.id _).snd.snd
      (fun p => (f p.1).waiting_initial p.2.val) (fun p => hf p.1))).finish (Fast.id _).snd
  · rw [Block.family_length]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))


theorem Specified.shortCover (h : Specified n x f) (hf : ∀ i, 0 < (f i).freq) (d : Nat) :
    ShortRows n (fun i => (f i).cover d) :=
  Small.bools ((h.N.poly.reindex Sigma.fst).mono fun p => Nat.le_of_eq
    (mem_layer.mp (Block.valid (t := f p.1) (h := d) (hf p.1) p.2.property)).1)

/-- A reusable construction with at most two splitting levels. The ambient
dimension b controls the budget and the largest leaf. -/
def Covers (d : Nat) :=
  ∀ {I A : Type} [Model A] {n b : I → Nat} {x : I → A} {f : I → Block},
  Specified n x f → (∀ i, 0 < (f i).freq) → (∀ i, (f i).n ≤ b i) →
  (∀ i, 4*(f i).n ≤ 2^d*b i + 4) →
  Batch n x (fun i => (f i).cover d) (fun i => 2^b i)

namespace Covers

def base : Covers 0 := by
  intro I A _ n b x f h hf _ hl
  apply ((h.family hf).grow _).change
  · intro i; rw [Block.cover]
  apply Within.ofFactor ((h.N.poly.slack 0).mul (.const 16))
  intro i
  have he := (f i).length_bound 0 (hf i)
  rw [Block.cover,Block.family_length] at he
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,← Nat.mul_pow]
  have g := hl i
  rw [Nat.pow_zero,Nat.one_mul] at g
  have r : (2*6)^(f i).n ≤ 16*2^b i := by
    apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 2*6 ≤ 2^4) _)
    rw [← Nat.pow_mul,Nat.mul_comm 16,show 16=2^4 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) g
  apply Nat.le_trans (Nat.mul_le_mul_left _ r)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

def step (d : Nat) (below : Covers d) : Covers (d+1) := by
  intro I A _ n b x f h hf hn hl
  have aux {J C : Type} [Model C] {n b : J → Nat} {x : J → C} {f : J → Block} {u : J → Allocation}
      (h : Specified n x f) (hf : ∀ i, 0 < (f i).freq)
      (hn : ∀ i, (f i).n ≤ b i) (hl : ∀ i, 4*(f i).n ≤ 2^(d+1)*b i + 4)
      (hu : Fast n x u) (hv : ∀ i, u i ∈ (f i).allocations) :
      Batch n x (fun i => (f i).joinMasks (Block.cover d) (u i)) (fun i => 2^b i) := by
    let a i := firstBlock (u i)
    let c i := (f i).lastBlock (u i)
    have he := h.first hu (fun i => (List.mem_filter.mp (hv i)).1)
    have hg := h.last he
    have ha := fun i => (Block.positive (hf i) (hv i)).1
    have hc := fun i => (Block.positive (hf i) (hv i)).2
    have fits (i : J) : (a i).n ≤ b i ∧ (c i).n ≤ b i ∧
        4*(a i).n ≤ 2^d*b i + 4 ∧ 4*(c i).n ≤ 2^d*b i + 4 := by
      obtain ⟨hu,hv,_⟩ := Block.properties (hv i)
      have e := hl i
      rw [Nat.pow_succ',Nat.mul_assoc] at e
      have := hn i
      unfold a c; omega
    have l := @below J C _ n b x _ he ha (fun i => (fits i).1) (fun i => (fits i).2.2.1)
    have r := @below J C _ n b x _ hg hc (fun i => (fits i).2.1) (fun i => (fits i).2.2.2)
    have hlen : Within n (fun i => ((a i).cover d).length*((c i).cover d).length)
        (fun i => 2^b i) := by
      apply Within.ofFactor ((he.N.poly.slack d).mul (hg.N.poly.slack d))
      intro i
      apply Nat.le_trans (Nat.mul_le_mul ((a i).length_bound d (ha i)) ((c i).length_bound d (hc i)))
      have hj : 2^(a i).n * 2^(c i).n ≤ 2^b i+1 := by
        rw [← Nat.pow_add,(Block.properties (hv i)).2.1]
        exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) (hn i))
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ hj)
      unfold a c
      exact Nat.le_of_eq (by ac_rfl)
    have hm := ((he.shortCover ha d).cross (hg.shortCover hc d)).arg x
    exact (l.cross r hlen).map (f := fun _ p => p.1++p.2) (hm.fst.append hm.snd).fast
  apply ((h.allocations _).flatPoly (f := fun i => (f i).joinMasks (Block.cover d))
    (((h.N.poly.add (.const 1)).pow 6).mono fun _ => Block.allocations_size _)
    (aux (h.member _) (fun z => hf z.1) (fun z => hn z.1) (fun z => hl z.1)
      (Fast.id _).snd (fun z => z.2.property))).change
  intro i; rw [Block.cover]

end Covers

def Specified.quarters (h : Specified n x f) (hf : ∀ i, 0 < (f i).freq) (hb : ∀ i, (f i).n ≤ b i) :
    Batch n x (fun i => (f i).cover 2) (fun i => 2^b i) :=
  @Covers.step 1 (Covers.step 0 Covers.base) I A _ n b x f h hf hb
    (fun i => by have := hb i; omega)

namespace Planned

def masks (h : Planned n x t) :
    Batch n x (fun i => (t i).masks) (fun i => rate (t i).n) :=
  (h.frame.quarters (b := fun i => (t i).n) (fun i => (t i).freq_pos)
    (fun _ => Nat.le_refl _)).grow (.by_le fun _ => cube_le_rate _)

theorem masksShort (h : Planned n x t) :
    ShortRows n (fun i => (t i).masks) :=
  h.frame.shortCover (fun i => (t i).freq_pos) 2

end Planned
end MSSC
