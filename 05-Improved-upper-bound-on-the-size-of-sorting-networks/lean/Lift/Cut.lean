module

public import Lift.Glue

/-! # Compiling a fixed variable-depth compressor -/
@[expose] public section
namespace VariableTree
open DarbouxLog SubQuadraticSort SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit


variable {R m d q n : Nat} {h : History} {T : Tree d m}

def countBound (d : Nat) := 2^(2^d)

theorem countBound_succ (d : Nat) : countBound (d+1) = countBound d * countBound d := by
  unfold countBound; rw [Nat.pow_succ 2 d,Nat.mul_two,Nat.pow_add]

/-- The certificate may depend on the word. The same gates and the same
list of centers work for every word and every valid valuation. -/
structure Output (R q : Nat) (h : History) (T : Tree d m)
    (W : Fin (width d m) → Nat) (net : Net) (C : List Bits) : Prop where
  wires : Uses W net
  cost : price*net.length + q*width d m ≤ maxCost R * width d m
  nonempty : 0<C.length
  count : C.length ≤ countBound d
  close : ∀ (v : Bits) {A a}, Witness R T h (v ∘ W) A → Progress R q a →
    ∃ w ∈ C, Limit R d (width d m) a A (mismatch W (applyCEs net v) w)

theorem halt {W : Fin (width d m) → Nat} (hq : target R ≤ q) (hb : q ≤ maxCost R) :
    Output R q h T W [] couple := by
  refine ⟨(fun _ hg => by cases hg),?_,by decide,?_,fun v A a hv ha => ?_⟩
  · simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using Nat.mul_le_mul_right (width d m) hb
  · exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_pos (by decide) : 1 ≤ 2^d)
  · obtain ⟨w,hw,he⟩ := majority W v
    exact ⟨w,hw,by rw [applyCEs,he]; exact Limit.stop hv.bounds ha hq d⟩

theorem pay {a b : Nat}
    (h₀ : price*a+(q+h.cost)*n ≤ maxCost R*n)
    (h₁ : price*b+(q+h.reflect.cost)*n ≤ maxCost R*n) :
    price*(n+a+b)+q*(2*n) ≤ maxCost R*(2*n) := by
  have he : h.cost*n + h.reflect.cost*n = price*n := by rw [← Nat.add_mul,h.cost_sum]
  rw [Nat.add_mul] at h₀ h₁
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q,Nat.mul_left_comm (maxCost R)]
  omega

theorem join {T₀ T₁ : Tree d m} {π : Fin (2*width d m) → Fin (2*width d m)}
    {W : Fin (2*width d m) → Nat} {s t : Net} {X Y : List Bits}
    (hq : q < target R) (hp : π ∈ perms (2*width d m)) (hi : Injective (W ∘ π))
    (hs : Output R (q+h.cost) h.lower T₀ (leftWires (W ∘ π)) s X)
    (ht : Output R (q+h.reflect.cost) h.upper T₁ (rightWires (W ∘ π)) t Y) :
    Output R q h (.node π T₀ T₁) W ((pairGates (W ∘ π) ++ s) ++ t)
      (combine (leftWires (W ∘ π)) X Y) := by
  obtain ⟨h₁,h₂,h₃⟩ := Uses.layer hi
  have he : ∀ i, ∃ j, W j = (W ∘ π) i := fun i => ⟨π i,rfl⟩
  refine ⟨((h₁.append (hs.wires.lifted h₂)).append (ht.wires.lifted h₃)).lifted he,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,pairGates_length]
    exact pay hs.cost ht.cost
  · rw [combine_length]; exact Nat.mul_pos hs.nonempty ht.nonempty
  · rw [combine_length,countBound_succ]; exact Nat.mul_le_mul hs.count ht.count
  · intro x A a hx ha
    cases hx with
    | @node _ _ _ _ _ _ _ _ A₀ A₁ _ hl hr hc =>
      let v := applyCEs (pairGates (W ∘ π)) x
      obtain ⟨e₁,e₂⟩ := split_input (W ∘ π) hi x
      have hv₀ : Witness R T₀ h.lower (v ∘ leftWires (W ∘ π)) A₀ := e₁.symm ▸ hl
      have hv₁ : Witness R T₁ h.upper (v ∘ rightWires (W ∘ π)) A₁ := e₂.symm ▸ hr
      obtain ⟨a₀,ha₀,hb₀⟩ := ha.step hq h
      obtain ⟨a₁,ha₁,hb₁⟩ := ha.step hq h.reflect
      obtain ⟨y,hy,hy'⟩ := hs.close v hv₀ ha₀
      obtain ⟨z,hz,hz'⟩ := ht.close v hv₁ ha₁
      refine ⟨_,combine_mem _ hy hz,?_⟩
      change Limit R (d+1) (2*width d m) a A (mismatch (n:=2*width d m) W _ _)
      rw [compiled hp hi hs.wires ht.wires x y z]
      exact Limit.join ha hb₀ hb₁ hc hy' hz'

theorem compile (T : Tree d m) (hv : ValidTree T)
    (W : Fin (width d m) → Nat) (hi : Injective W)
    (h : History) (q : Nat) (ha : q≤maxCost R) (hb : q+d*524288 ≥ target R) :
    ∃ net C, Output R q h T W net C := by
  induction T generalizing q h with
  | leaf =>
    rw [Nat.zero_mul,Nat.add_zero] at hb
    exact ⟨_,_,halt hb ha⟩
  | @node d m π T₀ T₁ ih₀ ih₁ =>
    by_cases hq : target R ≤ q
    · exact ⟨_,_,halt hq ha⟩
    have hq' := Nat.lt_of_not_le hq
    obtain ⟨hp,h₀,h₁⟩ := hv
    have hj : Injective (W ∘ π) := fun i j he => (perms_bijective hp).1 _ _ (hi _ _ he)
    obtain ⟨s,X,hs⟩ := ih₀ h₀ _ (leftWires_inj hj) h.lower _ (more _ _ hq' h) (cost_step _ _ _ h hb)
    obtain ⟨t,Y,ht⟩ := ih₁ h₁ _ (rightWires_inj hj) h.upper _
      (more _ _ hq' h.reflect) (cost_step _ _ _ h.reflect hb)
    exact ⟨_,_,join hq' hp hj hs ht⟩

end VariableTree
