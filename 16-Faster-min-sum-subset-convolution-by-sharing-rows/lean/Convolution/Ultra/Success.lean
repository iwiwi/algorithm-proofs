module

public import Convolution.Ultra.Compact

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! At most twice the number of inputs plus two exact checks.
A successful digit costs a linear sweep of the two input tables
up to polynomial factors in the dimension. -/

namespace MSSC.Ultra.Source

open Heavy Wide

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

theorem number (h : Source n x q r) :
    Within n (fun i => (chosen (q i) (r i)).length*(q i).w) (quick q) := by
  apply ((Within.refl n (quick q)).factor (.const 4)).mono
  intro i
  have a := chosen_le (h.ready.full i)
  have b : 0 < 2^(q i).n := Nat.pow_pos (by decide)
  change _ ≤ 2^(q i).n*(q i).w*4
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by unfold count at a; omega)

def decision (h : Source n x q r) :
    Work n x (fun i => test (q i) (r i)) (quick q) := by
  let l i := chosen (q i) (r i)
  have t := (h.member l).evaluate (h.short.arg x)
  have v : Within n (fun i => (l i).length) (quick q) :=
    h.number.mono fun i => Nat.le_mul_of_pos_right _ (h.pos i)
  have a : Batch n x (fun i => flags (q i) (r i)) (quick q) := by
    refine ⟨h.equations.collect (w:=fun i _ => (q i).w) t ?_,?_⟩
    · simp only [mass_const,Nat.mul_add,Nat.mul_one]
      exact h.number.add v
    · simp only [flags,List.length_map]; exact v
  exact (a.filter (f:=fun _ => (!·)) (Fast.id _).snd.not).code.finish (Fast.id _).empty

def byRow (h : Source n x q r) :
    Fast (fun p : Wide.Point (dim q) => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => r p.1 p.2.val) :=
  (h.get.member (masks q)).get ((ShortRows.cube h.poly).arg x)

def output (h : Source n x q r) (ht : ∀ i, exactRows (q i) (r i))
    (g : Fast n x (fun i => gaps (q i) (r i))) :
    Work n x (fun i => (q i).best (r i)) (quick q) := by
  let P := Wide.Point (dim q)
  let f i s := (q i).val ((r i s).headD blank) + gaps (q i) (r i) s
  have k := (ShortRows.cube h.poly).arg x
  have e (p : P) := head_ok (h.ready.full p.1) p.2.property
  have u := (h.member (masks q)).value ((h.byRow.head (emptyItem _)).see
    (item_small _ (h.poly.reindex Sigma.fst) (s:=fun p : P => p.2.val) (fun p => p.2.property)
      fun p => (h.ready.full _ _ p.2.property).2 _ (e p)))
  have v := (g.member (masks q)).get k
  have a := u.add (Long.short (v.see (Small.int ((Small.const 1).le (by
    intro p
    obtain ⟨_,_,e'⟩ := (attained (q p.1) (h.ready.full _ _ p.2.property).1).1
    rw [gaps,support_on _ p.2.property,← e']
    exact guess_le ..)))) _)
  apply (Long.fill (v:=f) h.dimension h.pos (.refl _ _) a).change
  intro i; funext s
  by_cases hs : s ∈ cube (q i).n
  · rw [support_on _ hs]
    unfold f gaps
    rw [support_on _ hs]
    exact answer (h.ready.full _) (ht _) hs
  · simp [support,Digit.best,hs]

def success (h : Source n x q r) (ht : ∀ i, test (q i) (r i) = true) :
    Work n x (fun i => ((q i).best (r i),(q i).next (r i))) (quick q) := by
  have e i := recovered (h.ready.full i) (ht i)
  have g := h.predictions
  exact (g.save ((h.attach _).output e (Fast.id _).snd)).both (h.advances e)

end MSSC.Ultra.Source
