module
public import Reach.Packing

@[expose] public section

/-! Prefix padding for lists and products. Every slot read or written is a single bounded word. -/
namespace Reach.Packed
open Wagner
variable {X Y Z : Type} {b k l h : Nat} {P : PredV X} {Q : PredV Y}

def someGood (P : PredV X) : PredV (Option X)
  | none => True
  | some x => P x

theorem Fits.option (m : Fits b k P) (p : 2 ≤ b) : Fits b (k+1) (someGood P) := by
  obtain ⟨f,h,j⟩ := m
  let g : Option X → Nat → Nat
    | none,_ => 0
    | some _,0 => 1
    | some x,i+1 => f x i
  refine ⟨g,?_,?_⟩
  · rintro (_|x) t (_|i) l <;> simp only [g] <;> first | omega | exact h _ t _ (by omega)
  rintro (_|x) (_|y) s t a
  · rfl
  · have := a 0 (by omega); simp [g] at this
  · have := a 0 (by omega); simp [g] at this
  exact congrArg some (j _ _ s t (fun i u => a (i+1) (by omega)))

theorem stripe {i j : Nat} (m : i < h) (r : j < k) : k*i+j < h*k := by
  have t := Nat.mul_le_mul_left k m
  rw [Nat.mul_succ] at t
  rw [Nat.mul_comm h k]; omega

theorem unstripe {i j : Nat} (r : j < k) :
    (k*i+j)/k=i ∧ (k*i+j)%k=j := by
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt r,Nat.mul_add_mod,Nat.mod_eq_of_lt r]
  simp

def items (P : PredV X) (h : Nat) (l : List X) :=
  l.length ≤ h ∧ ∀ x ∈ l, P x

theorem item_read {l : List X} (q : items P h l) (i : Nat) : someGood P l[i]? := by
  cases e : l[i]? with
  | none => trivial
  | some x => exact q.2 x (List.mem_of_getElem? e)

theorem Fits.list (m : Fits b k P) (p : 2 ≤ b) (h : Nat) : Fits b (h*(k+1)) (items P h) := by
  obtain ⟨f,w,j⟩ := m.option p
  refine ⟨fun l i => f l[i/(k+1)]? (i%(k+1)),?_,?_⟩
  · intro l t i _
    exact w _ (item_read t _) _ (Nat.mod_lt _ (by omega))
  intro x y s t a
  apply List.ext_getElem?
  intro i
  by_cases e : i<h
  · apply j _ _ (item_read s _) (item_read t _)
    intro u v
    have z := a _ (stripe e v)
    dsimp only at z
    rw [(unstripe v).1,(unstripe v).2] at z
    exact z
  rw [List.getElem?_eq_none (Nat.le_trans s.1 (by omega)),
    List.getElem?_eq_none (Nat.le_trans t.1 (by omega))]

theorem Fits.predicate [Listed X] (m : Fits b k (fun _ : X => True)) (p : 2 ≤ b) (h : Nat) :
    Fits b (h*(k+1)) (fun T : PredV X => size T ≤ h) := by
  apply (m.list p h).rel Lists
  · intro T a
    obtain ⟨l,u⟩ := listing T
    exact ⟨l,⟨by rw [←u.size_eq]; exact a,fun _ _ => trivial⟩,u⟩
  intro T U _ _ _ a c
  exact funext fun x => propext ((a.2 x).symm.trans (c.2 x))

end Reach.Packed
