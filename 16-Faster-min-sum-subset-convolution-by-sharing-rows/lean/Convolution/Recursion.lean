module

public import Convolution.Traverse

@[expose] public section
set_option autoImplicit false

/-! Useful forms of the call-tree rule, including the tensor product schedule. -/

namespace MSSC

variable {A B C I J : Type} [Model A] [Model B] [Model C] {n b d : I → Nat} {x : I → A} {y : I → B}

def Work.tree (calls : I → List I) (h : Poly n d) (pos : ∀ i, 0 < b i)
    (down : Work n x (fun i => (calls i).map x) b)
    (up : Work n (fun i => (x i,(calls i).map y)) y b)
    (child : ∀ i, ∀ j ∈ calls i, n j = n i ∧ d j < d i)
    (level : ∀ i, mass (calls i) b ≤ b i) :
    Work n x y b := by
  let budget := fun i => b i * ((d i + 1) * 3)
  suffices hh : Work n x y budget from
    hh.budget ((Within.refl n b).factor ((h.add (.const 1)).mul (.const 3)))
  apply Work.recurse calls down up (fun i j hj => (child i j hj).1)
  intro i
  have hab : mass (calls i) budget ≤ b i * (d i * 3) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right (d i * 3) (level i))
    rw [← mass_mul_right]
    exact mass_le fun j hj => Nat.mul_le_mul_left (b j)
      (Nat.mul_le_mul_right 3 (child i j hj).2)
  have hp := pos i
  unfold budget at *
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

abbrev When {I : Type} (p : I → Bool) (v : Bool) := {i // p i = v}

def Work.unary (p : I → Bool) (next : I → I) (defaultB : I → B)
    (h : Poly n d) (dec : ∀ i, p i = true → n (next i) = n i ∧ d (next i) < d i ∧ b (next i) ≤ b i)
    (hp : Fast n x p) (hd : Fast n x defaultB)
    (lower : Work (fun i : When p true => n i) (fun i => x i)
        (fun i => x (next i)) (fun i => b i))
    (raise : Work (fun i : When p true => n i) (fun i => (x i,y (next i)))
        (fun i => y i) (fun i => b i))
    (leaf : Work (fun i : When p false => n i) (fun i => x i) (fun i => y i) (fun i => b i)) :
    Work n x y b := by
  let calls i := if p i then [next i] else []
  let w i := b i + 1
  have lower' : Work n x (fun i => (calls i).map x) b := by
    apply hp.branch
    · apply Work.change ((lower.kpair ((Fast.nil _ A).work _) (.refl _ _) (.refl _ _)).finish
        (Work.cons _ _))
      intro i
      simp [calls, i.property]
    · apply Work.change ((Fast.nil _ A).work _)
      intro i; simp [calls, i.property]
  have raise' : Work n (fun i => (x i, (calls i).map y)) y b := by
    apply (hp.attach _).branch
    · have hh : Fast (fun i : When p true => n i) (fun i => (x i,(calls i).map y))
          (fun i => (x i,y (next i))) := by
        have e : Fast (fun i : When p true => n i) (fun i => (x i,(calls i).map y))
            (fun i => (x i,(calls i).map y)) := .id _
        exact e.fst.pair ((e.snd.head ((hd.pull Subtype.val).attach _)).change
          fun i => by simp [calls,i.property])
      exact hh.before raise
    · exact (Fast.id _).fst.before leaf
  apply Work.budget (b := w) _ (Within.by_le (b := w) (fun _ => Nat.le_refl _) |>.trans
    ((Within.refl n b).add ((Poly.const 1).within _)))
  apply Work.tree calls h (fun _ => Nat.zero_lt_succ _)
    (lower'.weaken fun i => Nat.le_succ _) (raise'.weaken fun i => Nat.le_succ _)
  · intro i j hj
    cases he : p i with
    | false => simp [calls,he] at hj
    | true =>
      simp [calls,he] at hj
      subst j
      exact ⟨(dec i he).1, (dec i he).2.1⟩
  · intro i
    cases he : p i with
    | false => simp [calls,he]
    | true => simpa [calls,he,w] using (dec i he).2.2

def Fast.unary (p : I → Bool) (next : I → I) (defaultB : I → B)
    (h : Poly n d) (dec : ∀ i, p i = true → n (next i) = n i ∧ d (next i) < d i)
    (hp : Fast n x p) (hd : Fast n x defaultB)
    (lower : Fast (fun i : When p true => n i) (fun i => x i) (fun i => x (next i)))
    (raise : Fast (fun i : When p true => n i) (fun i => (x i,y (next i))) (fun i => y i))
    (leaf : Fast (fun i : When p false => n i) (fun i => x i) (fun i => y i)) :
    Fast n x y :=
  Work.unary p next defaultB h (fun i hi => ⟨(dec i hi).1,(dec i hi).2,Nat.le_refl _⟩)
    hp hd lower raise leaf

end MSSC
