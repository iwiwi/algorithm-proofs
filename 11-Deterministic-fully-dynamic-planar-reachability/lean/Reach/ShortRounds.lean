module
public import Reach.RoundExecute

@[expose] public section

/-! A weighted loop with polylogarithmically many rounds. The induction over prefixes charges every repeated scan. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

omit [Store X] in
theorem tally_const (L : List X) (n : Nat) : tally (fun _ => n) L = L.length * (n+1) := by
  induction L with
  | nil => simp [tally]
  | cons x l ih => rw [tally_cons,ih,List.length_cons,Nat.succ_mul]; omega

theorem TinyCost.times (t : TinyCost Γ b) (a : I → Nat) :
    Soft Γ (fun i => b i*(a i+1)) a :=
  ⟨t.fact.choose,fun i => Nat.mul_le_mul_right _ (t.fact.choose_spec i)⟩

theorem TinyCost.range (t : TinyCost Γ b) (g : Quick Γ b) :
    Few Γ (fun i => List.range (b i)) :=
  ⟨g.range.fast t,t.ofLe (by simp)⟩

theorem next_index {l r : List Nat} (e : l ++ x::r = List.range n) :
    x = l.length ∧ l.length < n := by
  have h : l.length < n := by
    have := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_range] at this
    omega
  refine ⟨?_,h⟩
  have m := congrArg (fun a => a[l.length]?) e
  change (l++x::r)[l.length]? = (List.range n)[l.length]? at m
  simpa [List.getElem?_append_right (Nat.le_refl l.length),List.getElem?_eq_getElem (show l.length < (List.range n).length by simpa)] using m

theorem rounds {val : I → Nat → X} (g : Quick Γ b) (t : TinyCost Γ b)
    (h : bounded (Γ.size ∘ fun j : {p : I × Nat // p.2 ≤ b p.1} => j.val.1)
      (fun j => val j.val.1 j.val.2)) (z : Quick Γ (fun i => val i 0))
    (body : ∀ {J : Type} (Δ : Env J) (π : J → I) (k : J → Nat), Link Γ Δ π →
      (∀ j, k j < b (π j)) → Quick Δ k → Quick Δ (fun j => val (π j) (k j)) →
      Makes Δ (fun j => val (π j) (k j + 1)) (fun j => a (π j))) :
    Makes Γ (fun i => val i (b i)) a := by
  let L i := List.range (b i)
  let V (i : I) (p : List Nat) := val i p.length
  have u : AccSmall Γ.size L V := by
    have part (j : Split L) : j.pre.length ≤ b j.home := by
      have := congrArg List.length j.whole
      simp only [L,List.length_append,List.length_range] at this
      omega
    exact h.reindex fun j => ⟨(j.home,j.pre.length),part j⟩
  have k : ScanBody Γ L V (fun i _ => a i) := by
    intro J Δ π p x r d e m q
    have n j := next_index (e j)
    have l : Quick Δ (fun j => (p j).length) := q.congr (fun j => (n j).1)
    exact (body _ _ _ d (fun j => (n j).2) l m).congr (by intro j; simp [V])
  have c := scan (t.range g).read u z @k
  exact (c.slow ((t.times a).weaken (by intro i; simp [tally_const]))).congr (by simp [V])

end Reach.Alg
