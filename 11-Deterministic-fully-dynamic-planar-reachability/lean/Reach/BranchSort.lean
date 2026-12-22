module
public import Reach.ReturnOrder

@[expose] public section

/-! Ordering by the high and low return levels, with reversed numerical order on the left. A tie at a common minimum is the only extra comparison. -/
namespace Reach.LR
variable {E B V X : Type} {h : E → Nat} {s : E → Bool}
  {A C : PredV E} {e f g u v : E}

abbrev Key := Bool × Nat × Nat

def key (h : E → Nat) (s : E → Bool) (l t : E) : Key := (s t,h t,h l)

def Le (a b : Key) :=
  (a.1 = true ∨ b.1 = false) ∧
  (a.1 = true → b.1 = true → b.2.1 ≤ a.2.1 ∧ (a.2.1 = b.2.1 → b.2.2 ≤ a.2.2)) ∧
  (a.1 = false → b.1 = false → a.2.1 ≤ b.2.1 ∧ (a.2.1 = b.2.1 → a.2.2 ≤ b.2.2))

theorem total (a b : Key) : Le a b ∨ Le b a := by unfold Le; grind

theorem trans {a b c : Key} (t : Le a b) (u : Le b c) : Le a c := by unfold Le at *; grind

def ComparableMin (h : E → Nat) (s : E → Bool) (A C : PredV E) :=
  Common h s A C ∨ ((∀ a b, A a → A b → s a = s b) ∧ (∀ a b, C a → C b → s a = s b))

theorem sorted_request {l t m w : E} (a : Extrema h A l t) (b : Extrema h C m w)
    (q : PairRule h s A C) (o : Le (key h s l t) (key h s m w)) :
    Request h s A C true := by
  have al := a.limits _ a.high
  have bl := b.limits _ b.high
  unfold Le key at o
  dsimp only at o
  constructor
  · rintro e ⟨k,f,j,r⟩
    have x := a.limits _ k
    have y := b.limits _ j
    have m₁ : Dominates h A C t := ⟨a.high,f,j,by omega⟩
    rw [q.first _ _ ⟨k,f,j,r⟩ m₁]
    by_cases g : h l < h w
    · have := q.different _ _ m₁ ⟨b.high,l,a.low,g⟩
      grind
    grind
  rintro e ⟨k,f,j,r⟩
  have x := b.limits _ k
  have y := a.limits _ j
  have m₁ : Dominates h C A w := ⟨b.high,f,j,by omega⟩
  rw [q.second _ _ ⟨k,f,j,r⟩ m₁]
  by_cases g : h m < h t
  · have := q.different _ _ ⟨a.high,m,b.low,g⟩ m₁
    grind
  grind

theorem sorted_returns {l t m w : E} (a : Extrema h A l t) (b : Extrema h C m w)
    (q : PairRule h s A C) (d : ComparableMin h s A C)
    (o : Le (key h s l t) (key h s m w)) (u : A e) (v : C f) : Comes h s e f := by
  have z := sorted_request a b q o
  have i : h f < h e → s e = true := fun k => z.1 _ ⟨u,f,v,k⟩
  have j : h e < h f → s f = false := fun k => z.2 _ ⟨v,e,u,k⟩
  refine ⟨?_,by grind,by grind⟩
  by_cases g : h e = h f
  · by_cases r : Above h A e
    · obtain ⟨y,y₀,y₁⟩ := r
      exact Or.inr (z.2 f ⟨v,y,y₀,by omega⟩)
    by_cases r' : Above h C f
    · obtain ⟨y,y₀,y₁⟩ := r'
      exact Or.inl (z.1 e ⟨u,y,y₀,by omega⟩)
    rcases d with d|⟨a₀,b₀⟩
    · rw [d _ _ u v r r' g]; cases s f <;> simp
    rw [a₀ _ _ u a.high,b₀ _ _ v b.high]
    exact o.1
  grind

end Reach.LR
