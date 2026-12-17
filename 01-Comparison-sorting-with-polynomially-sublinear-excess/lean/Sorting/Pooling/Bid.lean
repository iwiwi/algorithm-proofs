module

public import Sorting.Pooling.RoundTrip
public import Sorting.Pooling.CDeliver
public import Sorting.Harvest

@[expose] public section

/-!
# Assigning at most one requested output to a member of a group
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
variable {X A I D : Type}

def offerValue (tag : X → D) (wins : X → Prop) (w : D → ℝ) (x : X) :=
  if wins x then w (tag x) else 0

theorem winning_tag (s : Finset A) (t : A → D) (d₀ : D)
    (w : D → ℝ) (R : X → A → Prop) :
    ∃ (tag : X → D) (wins : X → Prop),
      (∀ x, wins x → ∃ a ∈ s, R x a ∧ tag x = t a) ∧
      ∀ x, ∀ a ∈ s, R x a → w (t a) ≤ offerValue tag wins w x := by
  let S (x : X) := s.filter (R x)
  have h (x : X) : ∃ d, (S x).Nonempty →
      (∃ a ∈ s, R x a ∧ d = t a) ∧ ∀ a ∈ S x, w (t a) ≤ w d := by
    by_cases he : (S x).Nonempty
    · obtain ⟨a,ha,hb⟩ := exists_max_image (S x) (fun a => w (t a)) he
      exact ⟨t a,fun _ => ⟨⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,rfl⟩,hb⟩⟩
    · exact ⟨d₀,fun hh => (he hh).elim⟩
  choose tag ht using h
  refine ⟨tag,fun x => (S x).Nonempty,fun x hx => (ht x hx).1,?_⟩
  intro x a ha hr
  have he : a ∈ S x := mem_filter.mpr ⟨ha,hr⟩
  have hn : (S x).Nonempty := ⟨a,he⟩
  rw [offerValue,ite_eq_left hn]
  exact (ht x hn).2 a he

structure Delivery (I D : Type) where
  z : I → Span
  sent : Finset I
  f : I → D

variable {Ω Q : Type} [DecidableEq I] [Fintype D]
  {f : Ω → Q → Bool} {P : Ω → Prop} {g : I → Ω → ℝ}
  {u : Finset I} {B L a δ N : ℝ} {J : ℕ} {r : Crown.Request A N}
open Crown (fee error)
open Fold (distribute request_value)

theorem grant (h : Crown.Fits r B L a δ J) (c : Oracle f P g)
    (hc : u.card = Tourney.size J) (hu : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω ∧ g i ω ≤ L)
    (t : A → D) (d₀ : D) {w : D → ℝ} (hw : ∀ i, In01 (w i)) :
    Game f P (fun ω (y : Delivery I D) d =>
      (∀ i ∈ u, (y.z i).Within L ∧ Good B g ω y.z i) ∧ y.sent ⊆ u ∧
      (∀ i ∈ y.sent, ∃ j ∈ r.s, (y.z i).lo = 0 ∧ |(y.z i).hi-r.lo j| ≤ 2*δ ∧ y.f i = t j) ∧
      (d:ℝ)+(∑ i ∈ u, ((y.z i).fee B theta - fee B L)) ≤
        u.card*error B a + a*((∑ i ∈ y.sent, w (y.f i))-u.card*value w (distribute r t))) := by
  obtain ⟨tag,wins,ht,hb⟩ := winning_tag r.s t d₀ w (fun z : Span => fun j =>
    z.lo = 0 ∧ |z.hi-r.lo j| ≤ 2*δ)
  have hn (s : Span) : 0 ≤ offerValue tag wins w s := by
    unfold offerValue
    split
    · exact (hw _).1
    · exact le_rfl
  have hg := Crown.deliver h c hc hu (w := fun i => w (t i)) (fun _ _ => hw _) hn
    (fun i hi s hh he => hb s i hi ⟨hh,he⟩)
  apply hg.ret (fun z _ => ⟨z,u.filter (fun i => wins (z i)),fun i => tag (z i)⟩)
  intro ω _ z d ho
  refine ⟨ho.1,filter_subset _ _,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,⟨h₁,h₂⟩,he⟩ := ht _ (mem_filter.mp hi).2
    exact ⟨j,hj,h₁,h₂,he⟩
  · dsimp only
    rw [sum_filter,request_value]
    exact ho.2

end
end Sorting.Pooling
