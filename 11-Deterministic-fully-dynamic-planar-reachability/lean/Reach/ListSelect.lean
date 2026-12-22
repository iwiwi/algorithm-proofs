module
public import Reach.DepthStamp

@[expose] public section

/-! Filtering and optional projection are single scans, including actual construction of the output list. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X} {u : I → Bool} {v : I → Option X}

theorem Quick.toList (q : Quick Γ v) : Few Γ (fun i => (v i).toList) := by
  refine ⟨?_,(tinyConst _ 1).ofLe (by intro i; cases v i <;> simp)⟩
  apply q.optionCases
  · intro J Δ π t h
    exact (empty Δ).congr (by intro j; rw [h]; rfl)
  intro J Δ π x t h w
  exact (w.cons (empty _)).congr (by intro j; rw [h]; rfl)

theorem Quick.only (q : Quick Γ u) (w : Quick Γ f) :
    Quick Γ (fun i => if u i then Option.some (f i) else none) := q.ifTrue w.some (missing _)

theorem Quick.filterMap {m : I → X → Option Y} (q : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Makes Γ (fun i => (L i).filterMap (m i)) (fun i => (L i).length) := by
  apply (q.flatThin (op:=fun i x => (m i x).toList) (fun _ _ _ t p w => (h _ _ _ t p w).toList)).congr
  intro i
  induction L i with
  | nil => rfl
  | cons a l ih => cases h : m i a <;> simp [ih,h,List.filterMap]

theorem Quick.filter {m : I → X → Bool} (q : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Makes Γ (fun i => (L i).filter (m i)) (fun i => (L i).length) := by
  apply (q.filterMap (m:=fun i x => if m i x then Option.some x else none)
    (fun _ _ _ t p w => (h _ _ _ t p w).only w)).congr
  intro i
  induction L i with
  | nil => rfl
  | cons a l ih => cases v : m i a <;> simp [ih,v]

theorem Quick.chooseMap {p : I → X → Bool} {m : I → X → Y} (q : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => p (π j) (x j)))
    (k : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Makes Γ (fun i => ((L i).filter (p i)).map (m i)) (fun i => (L i).length) := by
  apply (q.filter (m:=p) @h).join
  intro J Δ π t r
  exact (r.map (m:=fun j => m (π j))
    (fun _ _ _ u v w => k _ _ _ (t.compose u) (fun i => (List.mem_filter.mp (v i)).1) w)).relax
      (fun _ => List.length_filter_le ..)

end Reach.Alg
