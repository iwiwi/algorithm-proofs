module
public import Two.Frontier.Rack

@[expose] public section
namespace Two.Machine
open Cell Keys Duo

variable {δ γ : Nat} {I : Type} {D : Context I} {n m : I → Nat}

def pricedLoop (D : Context I) (n : I → Nat) (st : I → Nat → Cell)
    (fee left : I → Nat → Nat) : Loop D (Round n) where
  root r := r.i
  initial i := ⟨i,0,Nat.zero_le _⟩
  same _ := rfl
  state r := pair (num r.j) (st r.i r.j)
  potential r := left r.i r.j+1
  bill r := if r.j < n r.i then fee r.i r.j else 1

/-- Run a variable-cost scan. The remaining budget can be a prefix
or suffix sum. Only the index and the data are in the machine state. -/
def scanBy (w : Word δ D (fun i => n i)) (v : Poly D n) (le : δ ≤ γ)
    (fee left : I → Nat → Nat)
    (sum : Budget D m (fun i => left i 0))
    (pay : ∀ i j, j < n i → fee i j + left i (j+1) ≤ left i j)
    (st : I → Nat → Cell) (init : Work γ D m (fun i => st i 0))
    (step : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {j : J → Nat}, (∀ t, j t<n (e t)) → Word δ E (fun t => j t) →
        Fast γ E (fun t => st (e t) (j t)) →
          Work γ E (fun t => fee (e t) (j t)) (fun t => st (e t) (j t+1))) :
    Work γ D m (fun i => st i (n i)) := by
  let L := pricedLoop D n st fee left
  let nxt := fun r : Round n => pair (num (r.j+1 : Nat)) (st r.i (r.j+1))
  let out := fun r : Round n => if r.j < n r.i then more (D.input r.i) (nxt r) else stop (st r.i r.j)
  have a := Access.loop L
  have r : Word δ L.ctx (fun t => t.j) :=
    ⟨L.stateFast.left,Short.nat ((v.atCtx a).mono Round.le)⟩
  apply Work.adjust _ (sum.add (Budget.self D m))
  apply L.run (out:=out)
  · exact (((Word.int D 0).read.weaken init.pos).both init).weaken (fun _ => Nat.le_add_left ..)
  · intro i; exact Nat.add_le_add_left (init.pos i) _
  · apply ((r.ltNat (w.atCtx a)).raiseTo γ le).choose
    · intro J E e k h
      have u := step (a.comp k) (j:=fun j => (e j).j) h (r.atCtx k) (L.stateFast.right.atCtx k)
      have z := u.pos
      refine ((((Word.int _ 1).read.weaken z).both (((L.base.atCtx k).weaken z).both
        ((((r.atCtx k).succ.read.raiseTo γ le).weaken z).both u))).eq
          (fun j => (ite_eq_left (h j)).symm)).weaken ?_
      intro j
      exact Nat.le_of_eq (ite_eq_left (h j)).symm
    · intro J E e k h
      apply Work.weaken (m:=fun _ => 1) _ (by intro j; exact Nat.le_of_eq (ite_eq_right (h j)).symm)
      exact (L.stateFast.right.atCtx k).stop.eq (fun j => (ite_eq_right (h j)).symm)
  · intro t
    unfold out
    split
    next l =>
      right
      refine ⟨⟨t.i,t.j+1,l⟩,rfl,rfl,?_⟩
      simp only [L,pricedLoop,ite_eq_left l]
      have := pay _ _ l
      omega
    next l =>
      have q := Nat.le_antisymm t.le (Nat.le_of_not_gt l)
      exact .inl ⟨by simp only [L,pricedLoop,q],by simp only [L,pricedLoop,ite_eq_right l]; omega⟩

end Two.Machine
