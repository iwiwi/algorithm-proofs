module

public import DynamicLIS.SquareReal

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

variable [LT K] [DecidableLT K] {s s' s'' : Phase K} {mode : Mode K}

/-- The controller uses the first positive integer whose square covers
the capacity. No square-root instruction is assumed. -/
structure Scale (n b : Nat) : Prop where
  pos : 0<b
  covers : n≤b*b
  first : ∀ i,0<i → i<b → i*i<n

theorem choose_scale (n : Nat) : ∃ b,Scale n b := by
  induction n with
  | zero => exact ⟨1,by constructor <;> intros <;> omega⟩
  | succ n ih =>
    obtain ⟨b,hb,hn,h⟩ := ih
    by_cases hc : n+1≤b*b
    · exact ⟨b,hb,hc,fun i hi hi' => Nat.lt_succ_of_lt (h i hi hi')⟩
    refine ⟨b+1,by omega,?_,?_⟩
    · rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
    intro i hi hi'
    by_cases he : i=b
    · subst i;omega
    exact Nat.lt_succ_of_lt (h i hi (by omega))

theorem Scale.upper (hs : Scale n b) : b*b≤4*(n+1) := by
  by_cases hb : b≤1
  · have := Nat.mul_le_mul hb hb;omega
  have hi := hs.first (b-1) (by omega) (by omega)
  have he : b≤2*(b-1) := by omega
  calc
    _ ≤ 2*(b-1)*(2*(b-1)) := Nat.mul_le_mul he he
    _ = 4*((b-1)*(b-1)) := by grind
    _ ≤ _ := by omega

theorem Scale.walk (hs : Scale n b) (hx : ws.length≤n) (hi : 0<i) (ht : i+t=b) :
    Journey (limit b) (.choose n i ws) (t+1) (.load b ws .fresh) := by
  have hn := hs.covers
  have hw := (limits b).1
  have hw' := (limits b).2.1
  induction t generalizing i with
  | zero =>
    have he : i=b := by omega
    subst i
    have ha := Journey.one (s:=.choose n b ws) (W:=limit b) rfl
      ⟨by omega,by omega,by omega,by omega⟩
    rw [tick,ite_eq_left hn] at ha
    exact ha
  | succ t ih =>
    have he := hs.first i hi (by omega)
    refine Journey.enter rfl ⟨by omega,by omega,by omega,by omega⟩ ?_
    rw [tick,ite_eq_right (by omega)]
    exact ih (by omega) (by omega)

theorem Scale.select (hs : Scale n b) (hx : ws.length≤n) :
    Journey (limit b) (.choose n 1 ws) b (.load b ws .fresh) := by
  have hb := hs.pos
  have h := hs.walk (t:=b-1) hx (show 0<1 by decide) (by omega)
  rwa [show b-1+1=b by omega] at h

end DynamicLIS.Square.Dual
