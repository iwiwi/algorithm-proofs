module

public import Sorting.Cup
public import Sorting.SplitGame
public import Sorting.Trim

@[expose] public section

/-!
# A recursive payoff certificate for tournament searches

A reward is a known real function of an output interval. It can express
demand for selected endpoints. The certificate compares charges on every
branch with a uniform mean over nominal ranks. The mean is only a number
computed by the algorithm.
-/

namespace Sorting
open Finset
noncomputable section

variable {Ω I Q : Type} {f : Ω → Q → Bool} {g : I → Ω → ℝ}
  {P P' : Ω → Prop} {u v : Finset I} {L θ β b a t U U' C C' : ℝ} {pay : Span → ℝ}

def net (z : Span) (L β θ : ℝ) (pay : Span → ℝ) := z.price L β θ - pay z

def Earn (f : Ω → Q → Bool) (P : Ω → Prop) (g : I → Ω → ℝ) (u : Finset I)
    (pay : Span → ℝ) (L β θ U C : ℝ) :=
  Game f P (fun ω (z : I → Span) d =>
    (∀ i ∈ u, (z i).Within U ∧ (z i).Has (g i ω)) ∧
    (d:ℝ) + ∑ i ∈ u, net (z i) L β θ pay ≤ C)

theorem Earn.mono (h : Earn f P g u pay L β θ U C)
    (hp : ∀ ω, P' ω → P ω) (hu : U ≤ U') (hc : C ≤ C') :
    Earn f P' g u pay L β θ U' C' := by
  apply Game.mono h hp
  intro ω _ z d h
  exact ⟨fun i hi => ⟨⟨(h.1 i hi).1.1,(h.1 i hi).1.2.trans hu⟩,(h.1 i hi).2⟩,h.2.trans hc⟩

variable [DecidableEq I]

def patch {A : Type} (u : Finset I) (z w : I → A) (i : I) : A :=
  if i ∈ u then z i else w i

theorem patch_sum {A : Type} (hd : Disjoint u v) (z w : I → A) (F : I → A → ℝ) :
    (∑ i ∈ u ∪ v, F i (patch u z w i)) =
      (∑ i ∈ u, F i (z i)) + ∑ i ∈ v, F i (w i) := by
  rw [sum_union hd]
  congr 1
  · exact sum_congr rfl (fun i hi => by simp only [patch,ite_eq_left hi])
  · exact sum_congr rfl (fun i hi => by simp only [patch,ite_eq_right (disjoint_right.mp hd hi)])

theorem Earn.add (h : Earn f P g u pay L β θ U C)
    (h' : Earn f P g v pay L β θ U C') (hd : Disjoint u v) :
    Earn f P g (u ∪ v) pay L β θ U (C+C') := by
  apply Game.bind h
  intro z d
  let k := h'.mono (P' := P) (fun _ h => h) le_rfl le_rfl
  apply Game.ret (Game.mono k (fun _ h => h.1) (fun _ _ _ _ h => h)) (fun w _ => patch u z w)
  intro ω hω w e hw
  constructor
  · intro i hi
    rcases mem_union.mp hi with hv|hv
    · rw [patch,ite_eq_left hv]; exact hω.2.1 i hv
    · rw [patch,ite_eq_right (disjoint_right.mp hd hv)]; exact hw.1 i hv
  · rw [patch_sum hd z w (fun _ s => net s L β θ pay),Nat.cast_add]
    linarith only [hω.2.2,hw.2]

namespace Tourney

/-- At a failed bin the price still has to be earned, with no assumption
on the resulting bands except that they are legal. At regular bins the
precise formula is available for computing the two continuation prices. -/
def Redeem (pay : Span → ℝ) : ℕ → Band → ℝ → Prop
  | 0, A, z => z ≤ pay A.val
  | j+1, A, z => ∃ (F : ℕ → ℝ) (E : ℝ), Reward (bins j) F E ∧ z ≤ mean (bins j) F ∧
    ∀ i < bins j, ∀ B D : Band, (Regular A j F i → Precise A B D j F i) →
      ∃ x y : ℝ, Redeem pay j B x ∧ Redeem pay j D y ∧ F i ≤ x+y

variable {j : ℕ} {A : Band} {x : I}

theorem redeem_zero (hp : ∀ z, 0 ≤ pay z) (j : ℕ) (A : Band) : Redeem pay j A 0 := by
  induction j generalizing A with
  | zero => exact hp _
  | succ j ih =>
    rw [Redeem]
    exact ⟨fun _ => 0,0,⟨bins_pos _,by norm_num,by simp⟩,by simp [mean],
      fun _ _ _ _ _ => ⟨0,0,ih _,ih _,by simp⟩⟩

def treeBudget (j : ℕ) (A : Band) (L θ β b z : ℝ) :=
  A.price j L θ β - z + ((size j:ℝ)-1)*(12*b^2-1)

theorem subtree_add {B D : Band} {s t z : ℝ} {F : ℕ → ℝ} {i d : ℕ}
    (h : Split A j F L θ b β i B D d) (hm : z ≤ mean (bins j) F)
    (he : F i ≤ s+t) :
    (d:ℝ) + (treeBudget j B L θ β b s + treeBudget j D L θ β b t) ≤
      treeBudget (j+1) A L θ β b z := by
  simp only [treeBudget,size_succ,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h.cost,hm,he]

theorem Cup.redeem_aux {R : Ω → Prop} (hc : Cup g R j u x) (hw : ∀ ω, P ω → R ω) (h : Redeem pay j A a)
    (hs : Small L θ b β) (c : Oracle f P g)
    (hn : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω) (hx : ∀ ω, P ω → A.Has (g x ω)) :
    Earn f P g u pay L β θ A.hi (treeBudget j A L θ β b a) := by
  induction hc generalizing P A a with
  | atom i =>
    apply Game.done (fun _ => A.val)
    intro ω hω
    constructor
    · intro i' hi'
      obtain rfl := mem_singleton.mp hi'
      exact ⟨⟨A.nnlo,le_rfl⟩,hx ω hω⟩
    · change a ≤ pay A.val at h
      have he : net A.val L β θ pay = A.price 0 L θ β - pay A.val := by
        rw [net,Band.price,Band.vol_zero,Band.reserve_zero]
        rfl
      simp only [sum_singleton,Nat.cast_zero,zero_add,he,treeBudget,
        show size 0 = 1 from rfl,Nat.cast_one,sub_self,zero_mul,add_zero]
      exact sub_le_sub_left h _
  | @merge j u v x y hd hu hv hxy ih ik =>
    rw [Redeem] at h
    obtain ⟨F,E,hr,hmean,hrec⟩ := h
    have hp (ω) (hω : P ω) : A.Has (g x ω) ∧ 0 ≤ g y ω ∧ g y ω ≤ g x ω :=
      ⟨hx ω hω,hn ω hω y (mem_union_right _ hv.member),hxy ω (hw ω hω)⟩
    have hsplit := split_game (c.cut x) (c.cut y) hp hs hr
    apply hsplit.bind
    rintro ⟨i,B,D⟩ d
    let S (ω : Ω) := P ω ∧ B.Has (g x ω) ∧ D.Has (g y ω) ∧ Split A j F L θ b β i B D d
    by_cases hh : ∃ ω, S ω
    · obtain ⟨ω,_,_,_,hok⟩ := hh
      obtain ⟨s,t,hs',ht',he⟩ := hrec i hok.valid B D hok.precise
      have h1 := ih (P := S) (fun ω h => hw ω h.1) hs'
        (c.restrict fun _ h => h.1) (fun ω h i hi => hn ω h.1 i (mem_union_left _ hi))
        (fun _ h => h.2.1)
      have h2 := ik (P := S) (fun ω h => hw ω h.1) ht'
        (c.restrict fun _ h => h.1) (fun ω h i hi => hn ω h.1 i (mem_union_right _ hi))
        (fun _ h => h.2.2.1)
      have hsum := (h1.mono (P' := S) (fun _ h => h) hok.capX le_rfl).add
        (h2.mono (fun _ h => h) hok.capY le_rfl) hd
      apply Game.mono hsum (fun _ h => h)
      intro ω _ z e hz
      refine ⟨hz.1,?_⟩
      rw [Nat.cast_add,add_assoc]
      exact (add_le_add_right hz.2 _).trans (subtree_add hok hmean he)
    · exact Game.done (fun _ => A.val) (fun ω hω => (hh ⟨ω,hω⟩).elim)

end Tourney
end
end Sorting
