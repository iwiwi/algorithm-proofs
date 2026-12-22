module
public import Reach.ScanHeavy

@[expose] public section

/-! A remaining-work measure suffices to prove termination and to bound execution. No bound on the cardinality of the ghost state space is used. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem Soft.weaken (q : Soft Γ a b) (l : ∀ i, m i ≤ a i) : Soft Γ m b :=
  ⟨q.choose,fun i => Nat.le_trans (l i) (q.choose_spec i)⟩

theorem Soft.point (l : ∀ i, a i ≤ b i + 1) : Soft Γ a b :=
  ⟨0,fun i => Nat.le_trans (l i) (Nat.le_mul_of_pos_left _ (factor_pos ..))⟩

theorem Soft.plus (q : Soft Γ a b) (p : Soft Γ m b) : Soft Γ (fun i => a i + m i) b := by
  obtain ⟨c,u⟩ := q
  obtain ⟨d,v⟩ := p
  exact ⟨max c d+2,fun i => bill_join (u i) (v i) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_succ _)⟩

theorem Soft.chain (q : Soft Γ a b) (p : Soft Γ b m) : Soft Γ a m := by
  obtain ⟨c,u⟩ := q
  obtain ⟨d,v⟩ := p
  exact ⟨c+d+1,fun i => bill_nested (u i) (v i)⟩

theorem Soft.zero_add (q : Soft Γ a b) : Soft Γ (fun i => a i + 1) b :=
  q.plus (Soft.point (by intro i; omega))

theorem Soft.nonnegative (Γ : Env I) (a : I → Nat) : Soft Γ (fun _ => 0) a :=
  Soft.point (by intro; omega)

theorem Makes.fast (q : Makes Γ f a) (p : Soft Γ a (fun _ => 0)) : Quick Γ f := q.slow p

theorem Makes.letFast (q : Makes Γ f a) (p : Soft Γ a b)
    (step : ∀ {J : Type} (Δ : Env J) (π : J → I), Link Γ Δ π →
      Quick Δ (fun j => f (π j)) → Makes Δ (fun j => g (π j)) (fun j => b (π j))) :
    Makes Γ g b :=
  (q.slow p).join step

variable {π : J → I} {u : J → X} {next : J → Y ⊕ J} {cost left : J → Nat} {out : J → Y}

def Ranks (π : J → I) (next : J → Y ⊕ J) (cost left : J → Nat) (out : J → Y) :=
  ∀ j, (next j = .inl (out j) ∧ cost j ≤ left j) ∨
    ∃ k, next j = .inr k ∧ π k = π j ∧ out k = out j ∧ cost j + left k < left j

omit [Store Y] in
theorem Ranks.closes (h : Ranks π next cost left out) (j : J) :
    ∃ t, Steps π next cost j (out j) t ∧ t ≤ left j+1 := by
  generalize e : left j = l
  induction l using Nat.strongRecOn generalizing j with
  | ind l ih =>
    rcases h j with ⟨a,b⟩ | ⟨k,a,b,c,d⟩
    · exact ⟨_,.stop a,by omega⟩
    obtain ⟨_,r,f⟩ := ih (left k) (by omega) k rfl
    rw [c] at r
    exact ⟨_,.step a b r,by omega⟩

theorem iter_rank {start : I → J}
    (small : bounded (Γ.size ∘ π) u) (root : ∀ i, π (start i) = i)
    (initial : Makes Γ (fun i => u (start i)) a)
    (body : ∀ {K : Type} (Ω : Env K) (ρ : K → J), Link Γ Ω (fun k => π (ρ k)) →
      Quick Ω (fun k => u (ρ k)) →
      Makes Ω (fun k => dispatch Γ π u (next (ρ k))) (fun k => cost (ρ k)))
    (move : Ranks π next cost left out) (limit : Soft Γ (fun i => left (start i)) a)
    (eq : ∀ i, out (start i) = g i) : Makes Γ g a := by
  obtain ⟨p,h⟩ := Classical.axiomOfChoice fun i => move.closes (start i)
  exact iterate small root initial body (work:=p)
    (fun i => (eq i) ▸ (h i).1) (limit.zero_add.weaken (fun i => (h i).2))

end Reach.Alg
