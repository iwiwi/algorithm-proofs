module
public import Planar.SDivide

@[expose] public section

namespace Planar.SCPU
open Cell QOrder
open scoped Classical

variable {A : Type} {h : Nat} {xs : List A} {a : A → Nat}

namespace Radix

noncomputable def first (a : A → Nat) (xs : List A) (h : Nat) := part xs (low a h)
noncomputable def last (a : A → Nat) (xs : List A) (h : Nat) := part xs (opp (low a h))
noncomputable def order (a : A → Nat) : Nat → List A → List A
  | 0,X => X
  | h+1,X => order a h (first a X h) ++ order a h (last a X h)

theorem split_perm (a : A → Nat) (xs : List A) (h : Nat) :
    (first a xs h ++ last a xs h).Perm xs := by
  have q := List.filter_append_perm (fun x => decide (low a h x)) xs
  refine Eq.mp (congrArg (fun f : A → Bool => (first a xs h ++ xs.filter f).Perm xs) ?_) q
  funext x
  by_cases k : low a h x <;> simp [opp,k]

theorem perm (a : A → Nat) (h : Nat) (xs : List A) : (order a h xs).Perm xs := by
  induction h generalizing xs with
  | zero => exact List.Perm.refl _
  | succ h ih =>
    rw [order]
    exact ((ih _).append (ih _)).trans (split_perm ..)

theorem sorted (d : Block xs a h) :
    (order a h xs).Pairwise (fun x y => a x ≤ a y) := by
  induction h generalizing xs with
  | zero =>
    rw [order]
    apply List.pairwise_iff_getElem.mpr
    intro i j m n _
    exact Nat.le_of_eq (by simpa [bucket] using d _ (List.getElem_mem m) _ (List.getElem_mem n))
  | succ h ih =>
    rw [order]
    apply List.pairwise_append.mpr
    refine ⟨ih (d.half (.inl rfl)),ih (d.half (.inr rfl)),?_⟩
    intro x m y n
    exact Nat.le_of_lt (d.before ((perm ..).mem_iff.mp m) ((perm ..).mem_iff.mp n))

theorem nil (a : A → Nat) (h : Nat) : order a h [] = [] :=
  List.eq_nil_of_length_eq_zero (perm a h []).length_eq

theorem sorted_ext {L R : List Nat} (l : L.Pairwise (· ≤ ·)) (r : R.Pairwise (· ≤ ·))
    (p : L.Perm R) : L = R := by
  induction L generalizing R with
  | nil => exact (List.eq_nil_of_length_eq_zero p.length_eq.symm).symm
  | cons x xs ih =>
    cases R with
    | nil => have := p.length_eq;simp at this
    | cons y ys =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp l
      obtain ⟨c,d⟩ := List.pairwise_cons.mp r
      have v : x = y := by
        rcases List.mem_cons.mp (p.mem_iff.mpr List.mem_cons_self) with e|u
        · exact e.symm
        rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with e|w
        · exact e
        exact Nat.le_antisymm (a y u) (c x w)
      subst y
      exact congrArg (List.cons x) (ih b d (List.Perm.cons_inv p))

theorem order_eq {L : List Nat} (d : Block L id h) : order id h L = QFast.order L := by
  have m := List.pairwise_mergeSort (le:=fun i j : Nat => decide (i ≤ j))
    (by simp;intros;omega) (by simp;intros;omega) L
  apply sorted_ext (sorted d) (by simpa [QFast.order] using m)
  exact (perm ..).trans (List.mergeSort_perm ..).symm

end Radix

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {A : I → Type} {L : ∀ i, List (A i)} {a : ∀ i, A i → Nat}
    {code : ∀ i, A i → Cell} {h : I → Nat}

def Keys (G : Ctx I) {A : I → Type} (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell)
    (a : ∀ i, A i → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, A (f j)⦄,
    Access G H f → (∀ j, x j ∈ L (f j)) → H.Fast (fun j => code (f j) (x j)) →
    H.Idx (fun j => a (f j) (x j))

theorem Keys.pull (q : G.Keys L code a) (u : Access G H f)
    {Y : ∀ j, List (A (f j))} (v : ∀ j, Y j ⊆ L (f j)) :
    H.Keys (A:=fun j => A (f j)) Y (fun j => code (f j)) (fun j => a (f j)) :=
  fun ⦃_ _ _ _⦄ w m => q (u.comp w) (fun j => v _ (m j))

theorem Keys.num {n : I → Nat} {X : I → List Nat} (u : G.Count n)
    (h : ∀ i, QBox.inside (X i) (n i)) :
    G.Keys (A:=fun _ => Nat) X (fun _ => nat) (fun _ => id) :=
  fun ⦃_ _ _ _⦄ w m q => ⟨q,(u.pull w).mono (fun j => Nat.le_of_lt (h _ _ (m j)))⟩

theorem Keys.digit (q : G.Keys L code a) (v : G.Idx h) (u : G.Small h) :
    (G.atItem L code).Test (fun j => decide (low (a j.i) (h j.i) j.x)) := by
  have y := G.item_access L code
  have x := q (x:=Item.x) y Item.mem (G.item_code L code)
  have b := (v.twoPow u).pull y
  apply Test.same (((x.div b).rem (Idx.const _ 2)).eq (Idx.const _ 0))
  intro j; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl

theorem Keys.halves (q : G.Keys L code a) (v : G.Idx h) (u : G.Small h)
    (xs : G.Fast (fun i => seq (code i) (L i))) :
    G.Paid (fun i => seq (code i) (Radix.first (a i) (L i) (h i))) (fun i => (L i).length) ∧
    G.Paid (fun i => seq (code i) (Radix.last (a i) (L i) (h i))) (fun i => (L i).length) := by
  have d := q.digit v u
  constructor
  · exact keepList (L:=L) (code:=code) xs (fun i x => decide (low (a i) (h i) x)) d
  · apply keepList (L:=L) (code:=code) xs (fun i x => decide (opp (low (a i) (h i)) x))
    exact d.neg.same (by intro x; by_cases k : low (a x.i) (h x.i) x.x <;> simp [opp,k])

end Ctx
end Planar.SCPU
