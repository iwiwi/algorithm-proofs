module

public import Lift.Planes

/-! # Rounding a lower envelope with integer scale -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {R n t : Nat} {T : Family} {h : History} {p : Rat} {x : Point}

theorem minimum_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ m, m<n ∧ P m
    · obtain ⟨m,hm,hp⟩ := he;exact ih m hm hp
    · exact ⟨n,hn,fun m hp => Nat.le_of_not_gt (fun hx => he ⟨m,hx,hp⟩)⟩

noncomputable def nearest (P : Nat → Prop) : Nat := by
  classical
  exact if he : ∃ n, P n then Classical.choose (minimum_nat P he) else 0

theorem nearest_spec {P : Nat → Prop} (he : ∃ n, P n) :
    P (nearest P) ∧ ∀ m, P m → nearest P ≤ m := by
  rw [nearest,dite_eq_left he]
  exact Classical.choose_spec (minimum_nat P he)

def fund (T : Family) (R : Nat) (h : History) (p : Rat) (x : Point) (n : Nat) : Prop :=
  ∃ A, T h p A ∧ ofRat (scale R) * A.read x ≤ ofRat n

noncomputable def rounded (T : Family) (R : Nat) (h : History) (p : Rat) (x : Point) :=
  nearest (fund T R h p x)

theorem scale_positive (R : Nat) : 0 < scale R :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem scale_pos (R : Nat) : 0 < ofRat (scale R) := embed_pos (rat_natCast_pos (scale_positive R))
theorem scale_nn (R : Nat) : 0 ≤ ofRat (scale R) := embed_nn (rat_natCast_nonneg _)

theorem rounded_spec (hc : Tables R T) (hp : 0≤p) (hp' : p≤1) (h : History) (x : Point) :
    fund T R h p x (rounded T R h p x) ∧
    rounded T R h p x ≤ 8*scale R ∧
    ∀ n, fund T R h p x n → rounded T R h p x ≤ n := by
  obtain ⟨a,ha,he⟩ := hc.free h p hp hp'
  have hf : fund T R h p x (8*scale R) := by
    refine ⟨_,he,?_⟩
    have hh := mul_le_left ha (scale_nn R)
    rw [Rat.natCast_mul,embed_mul]
    dsimp only [Plane.read]
    have he : ofRat ((8:Nat):Rat) = 8 := rfl
    rw [he];grind
  have hh := nearest_spec ⟨_,hf⟩
  exact ⟨hh.1,hh.2 _ hf,hh.2⟩

theorem entry_nn (hc : Tables R T) (hp : 0≤p) (hp' : p≤1) (hx : x.nn)
    {A : Plane} (ha : T h p A) : 0 ≤ A.read x := by
  obtain ⟨h₀,h₁⟩ := hc.floor h p hp hp' A ha
  apply le_trans _ (plane_nn hx h₀)
  apply cancel_q (embed_pos (rat_natCast_pos (show 0<2^43 by decide +kernel)))
  have hh := embed_nn (light_le hp (show 0≤1-p by grind))
  grind

theorem ceiling_plane (hc : Tables R T) (hp : 0≤p) (hp' : p≤1) (hx : x.nn)
    {A : Plane} (ha : T h p A) :
    ofRat (rounded T R h p x) ≤ ofRat (scale R) * A.read x + 1 := by
  have ht := (rounded_spec hc hp hp' h x).2.2
  generalize he : rounded T R h p x = n at *
  cases n with
  | zero =>
    have hn := mul_nn (scale_nn R) (entry_nn hc hp hp' hx ha)
    rw [Rat.natCast_ofNat, embed_zero];grind
  | succ n =>
    have hh : ofRat n ≤ ofRat (scale R) * A.read x := by
      rcases total _ _ with h|h
      · exact h
      · have hh := ht n ⟨A,ha,h⟩;omega
    rw [Rat.natCast_add,Rat.natCast_ofNat,ofRat_add,embed_one]
    exact add_le_add hh (le_refl _)

theorem ceiling_hull (hc : Tables R T) (hp : 0≤p) (hp' : p≤1) (hx : x.small p)
    {A : Plane} (ha : Hull T h p A) :
    ofRat (rounded T R h p x) ≤ ofRat (scale R) * A.read x + 1 := by
  let n := rounded T R h p x
  let u := ofRat (((n:Rat)-1)/scale R)
  have hu : ofRat (scale R) * u = ofRat n-1 := by
    rw [show u = _ from rfl,red_scale (scale_positive R),ofRat_sub,embed_one]
  have hh : ∀ B, T h p B → u ≤ B.read x := by
    intro B hb
    apply cancel_q (scale_pos R)
    rw [hu]
    have := ceiling_plane hc hp hp' hx.1 hb
    grind
  have hh' := mul_le_left (hull_le hx hh ha) (scale_nn R)
  rw [hu] at hh';grind

end VariableTree.Analysis
