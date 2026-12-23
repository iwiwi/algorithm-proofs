module

public import Convolution.Reserve.Slice

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 3500

/-! Compile the two covers, the frozen colorings, the assignment of
tasks to passes and the polynomial-size tests for each profile. -/

namespace MSSC.Reserve

theorem occupied (a b c : Nat) :
    ∃ P Q s, Cut P Q s ∧ s.length=a+b+c ∧ pop P=a ∧ pop Q=b := by
  induction c with
  | succ c ih =>
    obtain ⟨P,Q,s,h,hs,hp,hq⟩ := ih
    exact ⟨_,_,_,.outside h,by simp [hs,Nat.add_assoc],hp,hq⟩
  | zero =>
    induction b with
    | succ b ih =>
      obtain ⟨P,Q,s,h,hs,hp,hq⟩ := ih
      exact ⟨_,_,_,.right h,by simp [hs,Nat.add_assoc],hp,by simp [hq]⟩
    | zero =>
      induction a with
      | zero => exact ⟨_,_,_,.nil,rfl,rfl,rfl⟩
      | succ a ih =>
        obtain ⟨P,Q,s,h,hs,hp,hq⟩ := ih
        exact ⟨_,_,_,.left h,by simp [hs],by simp [hp],hq⟩

theorem cover_pos (t : Block) (h : 0 < t.freq) : 0 < (t.cover 2).length := by
  obtain ⟨P,Q,s,hc,hs,hp,hq⟩ := occupied t.a t.b t.c
  obtain ⟨D,hD,_⟩ := t.covered 2 h hs hc hp hq
  exact List.length_pos_of_mem hD

variable {I A : Type} [Model A] {n a b c m j : I → Nat} {x : I → A} {r : I → Profile}

theorem poly_loss (h : Poly n m) : Poly n (fun i => loss (m i)) :=
  ((h.slack 2).mul (h.slack 2)).mul ((Poly.const (3^3500)).mul ((h.add (.const 1)).pow 4))

def waysKnown (h : Param n x a) (g : Param n x b) (k : Param n x c) :
    Known n x (fun i => ways (a i) (b i) (c i)) :=
  (((h.add g).add k).binom (h.add g)).mul ((h.add g).binom h)

def light (t : Profile) : Prop := ways t.a t.b t.c ≤ passWork t.n*passes t.n

instance (t : Profile) : Decidable (light t) := by unfold light; infer_instance

def workKnown (h : Param n x m) : Known n x (fun i => passWork (m i)) :=
  (((h.power 1053514).div (h.power 1000000)).add (.nat _ 1)).mul h.pow2

def lightTest (h : Planned n x r) : Fast n x (fun i => decide (light (r i))) :=
  (waysKnown h.a h.b h.c).le ((workKnown h.N).mul (passKnown h.N))

def winTest (p : Pattern) (h : Planned n x r) :
    Fast n x (fun i => decide (winning p (r i).a (r i).b (r i).c)) := by
  let w := p.data
  have g (k : Nat) := (Known.nat x k).mul (h.N.div w.N).known
  have f := ((waysKnown h.a h.b h.c).mul (h.N.power 1000000)).le (h.N.power w.growth)
  exact (((g (w.a+w.x)).le h.a.known).and (((g (w.b+w.x)).le h.b.known).and
    (((g (w.a+w.z)).le h.c.known).and f))).change fun _ => by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq]; rfl

def colorsWork (h : Param n x a) (g : Param n x b) (k : Param n x c) (d : Nat)
    (hl : ∀ i, 2*(a i+b i+c i) ≤ m i+d) :
    let l i := colorings (a i) (b i) (c i)
    Certified (Batch n x l (fun i => 2^m i)) (ShortRows n l) := by
  have y : Specified n x (fun i => marks (a i) (b i) (c i)) :=
    ⟨h,g,k,.const _ 0,.const _ 0,.const _ 0⟩
  refine ⟨y.targets.grow (.ofFactor (.const (2^d)) ?_),y.short (fun _ => List.Sublist.refl _)⟩
  intro i
  change 3^(a i+b i+c i) ≤ _
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  rw [← Nat.pow_mul]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := hl i; omega)

def outerWork (p : Pattern) (h : Planned n x r) :
    Specified n x (fun i => outer (r i) (p.dims (r i).n)) :=
  let u := h.N.div p.data.N
  let v (k : Nat) := (Param.const x k).mul u
  ⟨h.a,h.b,h.c,(v _).add (v _),(v _).add (v _),(v _).add (v _)⟩

def innerWork (p : Pattern) (h : Planned n x r) :
    Specified n x (fun i => inner (p.dims (r i).n)) :=
  let u := h.N.div p.data.N
  let v (k : Nat) := (Param.const x k).mul u
  let g := outerWork p h
  ⟨g.X,g.Y,g.Z,v _,v _,v _⟩

def jobList (p : Pattern) (h : Planned n x r)
    (hw : ∀ i, winning p (r i).a (r i).b (r i).c) :
    let l i := jobs (r i) (p.dims (r i).n)
    Certified (Batch n x l (fun i => 2^(r i).n)) (ShortRows n l) := by
  let t i := p.dims (r i).n
  let m i := 2^(r i).n
  let a i := outer (r i) (t i)
  let c i := inner (t i)
  have ha : ∀ i, 0 < (a i).freq := fun i => outer_pos (hw i)
  have hc : ∀ i, 0 < (c i).freq := fun i => inner_pos _
  have he := outerWork p h
  have hg := innerWork p h
  have h₁ := he.quarters (b := fun i => (r i).n) ha (fun _ => Nat.le_refl _)
  have h₂ := hg.quarters (b := fun i => (r i).n) hc (fun i => by rw [inner_n];exact p.dims_le _)
  have len : Within n (fun i => ((a i).cover 2).length *
      (cross ((c i).cover 2) (frozen (r i) (t i))).length) m := by
    apply Within.ofFactor (poly_loss h.N.poly)
    intro i
    rw [← length_cross]
    exact Nat.le_trans (jobs_count (hw i)) (Nat.mul_le_mul_left _ (pass_upper _))
  obtain ⟨f,s⟩ := colorsWork (m := fun i => (r i).n)
    (he.a.sub he.X) (he.b.sub he.Y) (he.c.sub he.Z) 3500 (fun i => by
      rw [inactive (ha i)]
      have := p.dims_lo (r i).n
      unfold t; omega)
  have b := h₂.cross f (len.mono fun i => by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (cover_pos _ (ha i)))
    rw [length_cross]; exact Nat.le_refl _)
  exact ⟨h₁.cross b len,(he.shortCover ha 2).cross ((hg.shortCover hc 2).cross s)⟩

end MSSC.Reserve
