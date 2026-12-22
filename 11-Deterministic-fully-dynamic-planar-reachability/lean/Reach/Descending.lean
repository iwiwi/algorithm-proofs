module
public import Reach.WhileDo

@[expose] public section

/-! Primitive recursion along any descending sequence. Lists are accumulated in reverse order and share their tails. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

theorem bounded.fromCases {P : I → X → Prop} {s : I → Nat} (h : ∃ c, ∀ i x, P i x → valid (words (s i) c) (put x)) :
    BoundedOn s (P : I → X → Prop) := by
  obtain ⟨c,q⟩ := h
  exact ⟨c,fun j => q _ _ j.property⟩

theorem Quick.eqNat (h : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun i => decide (a i = b i)) :=
  (h.ifLe k (k.le h) (flag _ false)).congr (fun i => by split <;> simp <;> omega)

theorem Quick.neg {u : I → Bool} (h : Quick Γ u) : Quick Γ (fun i => !(u i)) :=
  (h.ifTrue (flag _ false) (flag _ true)).congr (fun i => by cases u i <;> rfl)

theorem Quick.nonzero (h : Quick Γ a) : Quick Γ (fun i => decide (0 < a i)) :=
  ((constant _ 1).le h).congr (fun _ => rfl)

theorem Quick.orElse {u v : I → Bool} (h : Quick Γ u) (k : Quick Γ v) :
    Quick Γ (fun i => u i || v i) :=
  (h.ifTrue (flag _ true) k).congr (fun i => by cases u i <;> rfl)

theorem Quick.both {u v : I → Bool} (h : Quick Γ u) (k : Quick Γ v) :
    Quick Γ (fun i => u i && v i) :=
  (h.ifTrue k (flag _ false)).congr (fun i => by cases u i <;> rfl)

theorem Quick.parity (h : Quick Γ a) : Quick Γ (fun i => decide (a i % 2 = 1)) :=
  (h.mod (constant _ 2)).eqNat (constant _ 1)

theorem Quick.descend {L : Nat → List X} {x : Nat → X} {next : Nat → Nat}
    (v : Quick Γ a) (word : bounded Γ.size (fun i => L (a i)))
    (base : L 0 = []) (peel : ∀ n, 0 < n → L n = L (next n) ++ [x n])
    (down : ∀ n, 0 < n → next n ≤ n)
    (q : ∀ {J : Type} (Δ : Env J) (b : J → Nat), Quick Δ b →
       Quick Δ (fun j => (next (b j),x (b j)))) :
    Makes Γ (fun i => L (a i)) (fun i => (L (a i)).length) := by
  let P (i : I) (z : Nat × List X) := z.1 ≤ a i ∧ L z.1 ++ z.2 = L (a i)
  let cont (_ : I) (z : Nat × List X) := decide (0 < z.1)
  let step (_ : I) (z : Nat × List X) := (next z.1,x z.1::z.2)
  let result (_ : I) (z : Nat × List X) := L z.1 ++ z.2
  let left (_ : I) (z : Nat × List X) := (L z.1).length
  have sm : BoundedOn Γ.size P := by
    obtain ⟨c,r⟩ := v.bound.natOut
    apply bounded.pair (f:=fun j : State P => (data j).1) (g:=fun j => (data j).2)
    · exact ⟨c,fun j => Nat.lt_of_le_of_lt j.property.1 (r (home j))⟩
    exact (word.reindex home).subset (fun j => by rw [←j.property.2]; apply List.subset_append_right)
  have h : Progress P cont step result (fun _ _ => 0) left := by
    constructor
    · intro i z e t
      have pos : 0 < z.1 := of_decide_eq_true t
      have eq : result i (step i z) = result i z := by simp [step,result,peel _ pos]
      refine ⟨⟨Nat.le_trans (down _ pos) e.1,eq.trans e.2⟩,eq,?_⟩
      simp [left,step,peel _ pos]
    · exact fun _ _ _ _ => Nat.zero_le _
  apply while_do (v.pair (empty _)) sm (by intro i; simp [P]) h
  · intro J Δ π u k r e; exact r.first.nonzero
  · intro J Δ π u k r e
    have w := q _ _ r.first
    exact w.first.pair (w.second.cons r.second)
  · intro J Δ π u k r e
    apply r.second.congr
    intro j
    have l := (e j).2
    have nz : (u j).1 = 0 := by simpa [cont] using l
    simp [result,nz,base]
  · exact Soft.point (fun _ => Nat.le_succ _)
  exact fun _ => List.append_nil _

end Reach.Alg
