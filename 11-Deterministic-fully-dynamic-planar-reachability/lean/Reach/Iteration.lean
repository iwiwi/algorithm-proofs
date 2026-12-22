module
public import Reach.LocalFrame

@[expose] public section

/-! Tail iteration with a fixed context. The control state may contain fields that are ghost information, but those fields are inaccessible to the term. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {π : J → I} {u : J → X} {next : J → Y ⊕ J} {cost : J → Nat}

def dispatch (Γ : Env I) (π : J → I) (u : J → X) : Y ⊕ J → Bool × Data
  | .inl y => (true,put y)
  | .inr j => (false,.pair (Γ.input (π j)) (put (u j)))

inductive Steps (π : J → I) (next : J → Y ⊕ J) (cost : J → Nat) : J → Y → Nat → Prop
  | stop {j : J} {y : Y} : next j = .inl y → Steps π next cost j y (cost j+1)
  | step {j k : J} {y : Y} {t : Nat} : next j = .inr k → π k = π j →
      Steps π next cost k y t → Steps π next cost j y (cost j+1+t)

theorem Steps.trace {j : J} {y : Y} (h : Steps π next cost j y t)
    (small : bounded (Γ.size ∘ π) u) :
    Trace (slot Γ π small) (fun j => dispatch Γ π u (next j)) cost j (put y) t := by
  induction h with
  | stop v => exact .stop (by rw [v]; rfl)
  | @step j k y t e h _ ih =>
    exact .more (j:=k) (by rw [e]; rfl)
      (by change Γ.size (π k) = Γ.size (π j); rw [h]) ih

theorem iterate {start : I → J} {work : I → Nat}
    (small : bounded (Γ.size ∘ π) u) (root : ∀ i, π (start i) = i)
    (initial : Makes Γ (fun i => u (start i)) a)
    (body : ∀ {K : Type} (Ω : Env K) (ρ : K → J), Link Γ Ω (fun k => π (ρ k)) →
      Quick Ω (fun k => u (ρ k)) →
      Makes Ω (fun k => dispatch Γ π u (next (ρ k))) (fun k => cost (ρ k)))
    (run : ∀ i, Steps π next cost (start i) (g i) (work i))
    (limit : Soft Γ work a) : Makes Γ g a := by
  have h := body (slot Γ π small) id (Link.slot small) (atSlot small)
  have orig : Makes Γ (fun i => (slot Γ π small).input (start i)) a := by
    apply initial.pack.congr
    intro i
    change Data.pair (Γ.input i) _ = .pair (Γ.input (π (start i))) _
    rw [root]
  exact replay (u:=start) (step:=fun j => dispatch Γ π u (next j)) (a:=cost) h orig
    (by intro i; change Γ.size (π (start i)) = _; rw [root]) (fun i => (run i).trace small) limit

theorem iter_le {start : I → J}
    (small : bounded (Γ.size ∘ π) u) (root : ∀ i, π (start i) = i)
    (initial : Makes Γ (fun i => u (start i)) a)
    (body : ∀ {K : Type} (Ω : Env K) (ρ : K → J), Link Γ Ω (fun k => π (ρ k)) →
      Quick Ω (fun k => u (ρ k)) →
      Makes Ω (fun k => dispatch Γ π u (next (ρ k))) (fun k => cost (ρ k)))
    (run : ∀ i, ∃ t, Steps π next cost (start i) (g i) t ∧ t ≤ a i + 1) :
    Makes Γ g a := by
  obtain ⟨work,h⟩ := Classical.axiomOfChoice run
  exact iterate small root initial body (work:=work) (fun i => (h i).1)
    ⟨0,fun i => Nat.le_trans (h i).2 (Nat.le_mul_of_pos_left _ (factor_pos ..))⟩

theorem Quick.early {ρ : K → J} {v : K → Y} {b : K → Nat}
    (w : Quick Ω v) (e : ∀ k, next (ρ k) = .inl (v k)) :
    Makes Ω (fun k => dispatch Γ π u (next (ρ k))) b :=
  (w.done.congr (by intro k; rw [e]; rfl)).cost b

theorem Link.again {ν : K → J} {ρ : K → J} {v : K → X} {b : K → Nat}
    (h : Link Γ Ω (fun k => π (ρ k))) (w : Makes Ω v b)
    (e : ∀ k, next (ρ k) = .inr (ν k)) (p : ∀ k, π (ν k) = π (ρ k))
    (r : ∀ k, u (ν k) = v k) :
    Makes Ω (fun k => dispatch Γ π u (next (ρ k))) b := by
  have q : Makes Ω (fun k => (false,Data.pair (Γ.input (π (ρ k))) (put (v k)))) b :=
    (((flag _ false).cost _).pair ((h.prev.cost _).pair w)).eq (fun _ => rfl)
  apply q.congr
  intro k
  rw [e,dispatch,p,r]

end Reach.Alg
