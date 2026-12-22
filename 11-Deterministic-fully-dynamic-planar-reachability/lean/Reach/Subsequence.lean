module
public import Reach.Prune
public import Reach.Publish

@[expose] public section

namespace Reach.Same
open Gap

/-- An increasing list of original positions. -/
structure Ordered (n : Nat) (l : List Nat) : Prop where
  valid : ∀ x, x ∈ l → x < n
  sorted : l.Pairwise (· < ·)

variable {n a b : Nat} {v w : List Nat}

def point (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0

theorem point_eq {i : Nat} (h : i < v.length) : point v i = v[i] := by
  simp [point,List.getElem?_eq_getElem h]

theorem point_mem {i : Nat} (h : i < v.length) : point v i ∈ v := by
  rw [point_eq h]
  exact List.getElem_mem h

theorem locate {x : Nat} (m : x ∈ v) : ∃ i, i < v.length ∧ point v i = x := by
  obtain ⟨i,l,eq⟩ := List.mem_iff_getElem.mp m
  exact ⟨i,l,(point_eq l).trans eq⟩

theorem Ordered.inc (o : Ordered n v) (i j : Nat) (a : i < j) (b : j < v.length) :
    point v i < point v j := by
  rw [point_eq (Nat.lt_trans a b),point_eq b]
  exact List.pairwise_iff_getElem.mp o.sorted i j _ _ a

theorem Ordered.inj (o : Ordered n v) (i j : Nat) (a : i < v.length) (b : j < v.length)
    (eq : point v i = point v j) : i = j := by
  by_cases f : i < j
  · have := o.inc i j f b
    omega
  by_cases g : j < i
  · have := o.inc j i g a
    omega
  omega

theorem Ordered.nodup (o : Ordered n v) : v.Nodup :=
  o.sorted.imp (fun h => Nat.ne_of_lt h)

theorem smaller {X : Type} [DecidableEq X] {l r : List X}
    (unique : l.Nodup) (sub : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨miss,nodup⟩ := List.nodup_cons.mp unique
    have m : x ∈ r := sub (by simp)
    have pos := List.idxOf_lt_length_of_mem m
    have le := ih (r := r.erase x) nodup (by
      intro y e
      have ne : y ≠ x := fun eq => miss (eq ▸ e)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ e)))
    rw [List.length_erase_of_mem m] at le
    rw [List.length_cons]; omega

noncomputable def pick (v : List Nat) (R : Row) : List Nat :=
  open Classical in v.filter (fun x => decide (R x))

theorem picked (R : Row) (x : Nat) : x ∈ pick v R ↔ x ∈ v ∧ R x := by
  classical
  simp [pick]

theorem Ordered.pick (o : Ordered n v) (R : Row) : Ordered n (Same.pick v R) :=
  ⟨fun _ h => o.valid _ ((picked _ _).mp h).1,o.sorted.sublist List.filter_sublist⟩

theorem no_more (v : List Nat) (R : Row) : (pick v R).length ≤ v.length :=
  List.length_filter_le _ _

theorem count_union (v : List Nat) (A B : Row) :
    (pick v A).length + (pick v B).length =
    (pick v (fun i => A i ∨ B i)).length + (pick v (fun i => A i ∧ B i)).length := by
  classical
  induction v with
  | nil => simp [pick]
  | cons x l ih =>
    by_cases a : A x <;> by_cases b : B x <;>
      simp [pick,a,b] at ih ⊢ <;> omega

theorem count_exclusive (v : List Nat) (A B C : Row)
    (ab : ∀ i, A i → B i → False)
    (ac : ∀ i, A i → C i → False)
    (bc : ∀ i, B i → C i → False) :
    (pick v A).length + (pick v B).length + (pick v C).length ≤ v.length := by
  classical
  induction v with
  | nil => simp [pick]
  | cons x l ih =>
    have no1 := ab x
    have no2 := ac x
    have no3 := bc x
    by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;>
      simp_all [pick] <;> omega

def via (v : List Nat) (P Q part : Row) (y : Nat) :=
  ∃ i, i < v.length ∧ point v i = y ∧ ¬P i ∧ ¬Q i ∧ part i

theorem inside_size {P Q : Row} (o : Ordered n v) :
    (pick v (via v P Q (Inside a b))).length ≤ b-a := by
  let l := (List.range' a (b-a)).map (point v)
  have sub : pick v (via v P Q (Inside a b)) ⊆ l := by
    intro y e
    obtain ⟨_,i,_,rfl,_,_,ia,ib⟩ := (picked _ _).mp e
    exact List.mem_map.mpr ⟨i,List.mem_range'.mpr ⟨i-a,by omega,by omega⟩,rfl⟩
  have le := smaller (o.pick _).nodup sub
  simpa [l] using le

theorem outside_size {P Q : Row} (o : Ordered n v) :
    (pick v (via v P Q (Outside a b))).length ≤ a+(v.length-b) := by
  let l := (List.range a ++ List.range' b (v.length-b)).map (point v)
  have sub : pick v (via v P Q (Outside a b)) ⊆ l := by
    intro y e
    obtain ⟨_,i,il,rfl,_,_,p⟩ := (picked _ _).mp e
    refine List.mem_map.mpr ⟨i,List.mem_append.mpr ?_,rfl⟩
    rcases p with ia|ib
    · exact .inl (List.mem_range.mpr ia)
    · exact .inr (List.mem_range'.mpr ⟨i-b,by omega,by omega⟩)
  have le := smaller (o.pick _).nodup sub
  simpa [l] using le

theorem no_both {P Q : Row} (o : Ordered n v) (i : Nat)
    (h : via v P Q (Inside a b) i) (k : via v P Q (Outside a b) i) : False := by
  obtain ⟨x,xl,rfl,_,_,ax,xb⟩ := h
  obtain ⟨y,yl,eq,_,_,p⟩ := k
  have e := o.inj y x yl xl eq
  rcases p with ay|yb <;> omega

end Reach.Same
