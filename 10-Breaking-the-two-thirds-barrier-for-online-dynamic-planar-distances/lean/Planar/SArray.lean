module
public import Planar.STrieFast

@[expose] public section

namespace Planar.SCPU.Trie
open Cell

variable {i j k : Nat}

theorem height {k : Nat} :
    depth k ≤ depth (parent k)+1 := by
  have a : parent k + 1 < 2^(depth (parent k)+1) := Nat.lt_log2_self
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega : k+1 ≠ 0)).mpr
  rw [Nat.pow_succ]
  unfold parent at *
  omega

theorem total (x : Cell) : x.head.weight+x.tail.weight ≤ x.weight := by
  cases x <;> simp [head,tail,weight]

theorem set_size (t : Cell) (i : Nat) (x : Cell) :
    (set t i x).weight ≤ t.weight + (2*depth i+1+x.weight) := by
  have b := total t
  by_cases q : i = 0
  · subst i;rw [set_zero,weight];omega
  have l := set_size (child t i) (parent i) x
  have k := total t.tail
  have a := drop q
  rw [set_ne q]
  unfold replace child at *
  cases h : right i <;> simp only [h,Bool.false_eq_true,↓reduceIte,weight] at l ⊢ <;> omega
termination_by i
decreasing_by exact smaller q

theorem set_set (t v w : Cell) (k : Nat) :
    set (set t k v) k w = set t k w := by
  by_cases q : k = 0
  · simp [q]
  rw [set_ne q,set_ne q,set_ne q,child_replace,ite_eq_left rfl,set_set]
  unfold replace
  cases right k <;> rfl
termination_by k
decreasing_by exact smaller q

theorem set_comm (t v w : Cell) (i j : Nat) (p : i ≠ j) :
    set (set t i v) j w = set (set t j w) i v := by
  by_cases a : i = 0
  · subst i
    rw [set_zero,set_zero,set_ne (Ne.symm p),set_ne (Ne.symm p)]
    unfold child replace
    cases right j <;> rfl
  by_cases b : j = 0
  · subst j
    rw [set_zero,set_zero,set_ne a,set_ne a]
    unfold child replace
    cases right i <;> rfl
  rw [set_ne a,set_ne b,set_ne b,set_ne a,child_replace,child_replace]
  by_cases eq : right i = right j
  · have ne : parent i ≠ parent j := fun h => p (unique a b h eq)
    rw [ite_eq_left eq,ite_eq_left eq.symm,set_comm _ _ _ _ _ ne]
    unfold replace child
    rw [eq]
    cases right j <;> rfl
  · rw [ite_eq_right eq,ite_eq_right (Ne.symm eq)]
    unfold replace
    cases l : right i <;> cases r : right j <;> first | rfl | exact False.elim (eq (l.trans r.symm))
termination_by i
decreasing_by exact smaller a

def pack (xs : List Nat) (f : Nat → Cell) :=
  xs.foldr (fun k t => set t k (f k)) nil

theorem get_from (xs : List Nat) (f : Nat → Cell) (i : Nat) :
    get (pack xs f) i = if i ∈ xs then f i else nil := by
  induction xs with
  | nil => simp [pack]
  | cons k xs ih =>
    change get (set (pack xs f) k (f k)) i = _
    by_cases q : i = k
    · simp [read_write,q]
    · simp [read_write,q,ih]

theorem same (xs : List Nat) (f g : Nat → Cell) (e : ∀ i ∈ xs, f i = g i) :
    pack xs f = pack xs g := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    simp only [pack,List.foldr_cons] at *
    rw [e i List.mem_cons_self,ih (fun x m => e _ (List.mem_cons_of_mem _ m))]

theorem edit_from (xs : List Nat) (f g : Nat → Cell) (i : Nat) (m : i ∈ xs) (u : xs.Nodup)
    (e : ∀ k ∈ xs, k ≠ i → f k = g k) :
    set (pack xs f) i (g i) = pack xs g := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    obtain ⟨ne,w⟩ := List.nodup_cons.mp u
    change set (set (pack xs f) j (f j)) i _ = set (pack xs g) j _
    by_cases q : i = j
    · subst j
      rw [set_set,same xs f g (fun t h => e t (List.mem_cons_of_mem _ h)
        (by intro z;subst t;contradiction))]
    · rw [set_comm _ _ _ _ _ (Ne.symm q),
        ih ((List.mem_cons.mp m).resolve_left q) w (fun k h => e k (List.mem_cons_of_mem _ h)),
        e _ List.mem_cons_self (Ne.symm q)]

end Planar.SCPU.Trie
