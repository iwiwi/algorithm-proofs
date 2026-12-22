module
public import Reach.DepthComes

@[expose] public section

/-! A return is placed next to the branch at its head. Within one side of one such branch the head positions are in reverse tip order. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def stemOf (e : Back A E) (x : Nat) := child A (head e) x ∧ anc A x (tail e)

structure Placed (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) (s : Back A E → Bool) : Prop where
  side : ∀ ⦃e⦄, inRoot r e → s e = direction k e
  near : ∀ ⦃e f : Back A E⦄ ⦃x⦄, inRoot r e → inRoot r f → stemOf e x → height f ≤ height e →
    (between (tip k e) (plug k e) (tip k f) ∨ between (tip k e) (plug k e) (plug k f)) →
    anc A x (tail f)
  reverse : ∀ ⦃e f : Back A E⦄ ⦃x⦄, inRoot r e → inRoot r f → stemOf e x → stemOf f x →
    head e = head f → s e = s f → tip k e < tip k f → plug k f < plug k e

variable {k : Rank} {sides : Back A E → Bool}
namespace Tour
variable (t : Tour A E r k)
include t

theorem sign_iff (u : inRoot r e) (p : Placed A E r k sides) :
    (sides e = true ↔ plug k e < tip k e) ∧
    (sides e = false ↔ tip k e < plug k e) := by
  have x := t.tip_ne u
  rw [p.side u,direction]
  simp; omega

theorem cross_at_tie (p : Placed A E r k sides)
    (u : inRoot r e) (v : inRoot r f) (a : stemOf e x) (b : stemOf f x)
    (i : head e = head f) (j : tip k e < tip k f) (q : LR.Comes height sides e f) :
    apart k e f := by
  obtain ⟨c,d⟩ := t.sign_iff u p
  obtain ⟨m,n⟩ := t.sign_iff v p
  have y := q.1
  have z := fun h => p.reverse u v a b i h j
  unfold apart between
  cases l : sides e <;> cases w : sides f <;> simp [l,w] at c d m n y z <;> omega

theorem cross_strict (p : Placed A E r k sides)
    (u : inRoot r e) (v : inRoot r f) (l : height f < height e)
    (i : tip k e < tip k f → LR.Comes height sides e f)
    (j : tip k f < tip k e → LR.Comes height sides f e) :
    ¬between (tip k e) (plug k e) (tip k f) := by
  intro m
  obtain ⟨a,b⟩ := t.sign_iff u p
  have n : e ≠ f := fun h => Nat.ne_of_lt l (congrArg height h.symm)
  obtain ⟨h,_,w,_⟩ := t.different u v n
  by_cases e₀ : tip k e < tip k f
  · have g := i e₀
    have k : sides e=true := by
      cases o : sides e
      · have u := g.1.resolve_left (by simp [o])
        have := g.2.2 o u; omega
      rfl
    have := a.mp k; unfold between at m; omega
  have g := j (by omega)
  have k : sides e=false := by
    cases o : sides e
    · rfl
    have u := g.1.resolve_right (by simp [o])
    have := g.2.1 u o; omega
  have := b.mp k
  unfold between at m; omega

end Tour

end Reach.DF
