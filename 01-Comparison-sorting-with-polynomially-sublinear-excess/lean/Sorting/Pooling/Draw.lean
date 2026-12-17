module

public import Sorting.Pooling.Bid

@[expose] public section

/-!
# Tournament passes starting from unit intervals
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold (distribute request_cap)
open Crown (Request)
open Tourney (size)

def Raw (_ : Unit) (z : Span) := z.lo = 0 ∧ z.hi = 1
def Tagged {D : Type} (x : D → ℝ) (δ : ℝ) (p : D) (z : Span) :=
  z.lo = 0 ∧ |z.hi-x p| ≤ 2*δ
def smallGroup {I : Type} (n : ℕ) (u _ : Finset I) := u.card < n

variable {I D Q Ω : Type} [Fintype D] {B a δ M σ : ℝ} {J : ℕ}
  {r : Request D 1} {f : Ω → Q → Bool} {P : Ω → Prop} {g : I → Ω → ℝ}
  {z : I → Span} {u : Finset I}
def draw (h : Crown.Fits r B 1 a δ J) (hm : 0 ≤ M) (hs : 0 < σ) :
    Process Unit D where
  B := B
  price := a
  extra := 0
  error := Crown.error B a
  group := size J
  scale := σ
  pp := h.pos.le
  ep := by
    have := h.pos
    have := h.hs.bp
    unfold Crown.error Crown.fund theta
    positivity
  gp := Nat.cast_nonneg _
  sp := hs
  pre := Raw
  post := Tagged r.lo δ
  k _ := distribute r id
  kernel := fun _ => (request_cap _ _).weaken (by norm_num)
  plan _ := M
  aim := M • distribute r id
  nn := fun d => mul_nonneg hm ((request_cap r id).1 d)
  covers := fun d => by simp [move]

omit [Fintype D] in
theorem Raw.fee {s : Span} {p : Unit} (h : Raw p s) (B : ℝ) :
    s.fee B theta = Crown.fee B 1 := by
  simp only [Span.fee,Span.price,Span.len,h.1,h.2,sub_zero,Crown.fee]

def raw (u : Finset I) (z : I → Span) : Lot I Unit := ⟨z,u,fun _ => (),∅⟩

omit [Fintype D] in
theorem counts_raw (u : Finset I) (z : I → Span) (i : Unit) :
    (raw u z).counts i = (u.card:ℝ) := by
  simp [raw,Lot.counts,tally,part]

theorem draw_fits (h : Crown.Fits r B 1 a δ J) (hm : 0 ≤ M) (hs : 0 < σ)
    (hu : (u.card:ℝ) ≤ M) (hz : ∀ i ∈ u, Raw () (z i)) :
    (draw h hm hs).Fits (raw u z) :=
  ⟨disjoint_empty_right _,hz,fun i => (counts_raw u z i).le.trans hu⟩

theorem draw_rules [DecidableEq I] (h : Crown.Fits r B 1 a δ J) (hm : 0 ≤ M)
    (hs : 0 < σ) (c : Oracle f P g) (d₀ : D) (hz : ∀ i ∈ u, Raw () (z i))
    (hp : ∀ ω, P ω → Proper B g ω z) :
    (draw h hm hs).Rules (raw u z) f P g (smallGroup (size J)) := by
  intro v hv _ _ hl w hw
  obtain ⟨y,hy,hc⟩ := exists_subset_card_eq (show size J ≤ v.card from le_of_not_gt hl)
  have he (i) (hi : i ∈ y) := hz _ (hv (hy hi))
  have hh (ω) (hω : P ω) (i) (hi : i ∈ y) : 0 ≤ g i ω ∧ g i ω ≤ 1 := by
    rw [←(he i hi).1,←(he i hi).2]
    exact (hp ω hω i).2
  apply (grant h c hc hh id d₀ hw).ret (fun a _ => ⟨y,∅,a.z,a.sent,a.f⟩)
  intro ω _ o d ho
  refine ⟨hy,empty_subset _,?_,Nat.cast_le.mpr hc.le,ho.2.1,?_,?_,?_⟩
  · simp only [card_empty,add_zero,hc,size]
    positivity
  · simp only [union_empty]
    exact fun i hi => (ho.1 i hi).2
  · intro i hi
    obtain ⟨j,_,hh,hl,hf⟩ := ho.2.2.1 i hi
    exact ⟨hh,by change |(o.z i).hi-r.lo (o.f i)| ≤ _;rwa [hf]⟩
  · dsimp only [draw,bill,raw]
    rw [union_empty,zero_mul,add_zero,sum_const,nsmul_eq_mul,mul_comm (Crown.error _ _)]
    have eq := sum_congr (s₁ := y) (s₂ := y) (g := fun i => (o.z i).fee B theta - Crown.fee B 1)
      rfl (fun i hi => congrArg ((o.z i).fee B theta - ·) ((he i hi).fee B))
    rw [eq]
    exact ho.2.2.2

end
end Sorting.Pooling
