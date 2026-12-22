module
public import Reach.CrossRows

@[expose] public section

/-! The segment networks can use adjacent labels from a finite arena.
Listing addresses defines the allocation mathematically. A tree traversal
can set them as it emits the nodes. -/
namespace Reach.Contours
open Same Linear _root_.Reach.Dyadic

variable {V A B : Type} {c : Frame V} {L : List (Slice V)} {T : PredV V}

def clean (L : List (Slice V)) := L.filter (fun z => 0 < z.cells.length)

theorem filter_cost (f : A → Nat) (p : A → Bool) (s : List A) :
    ((s.filter p).map f).sum ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · simp only [List.map_cons,List.sum_cons]; omega
    · omega

theorem nonempty_cells (L : List (Slice V)) :
    ∀ z, z ∈ clean L → 0 < z.cells.length :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

theorem filter_plan {R : Rel V} {a b : Nat} (h : Plan c T L a b R) :
    Plan c T (clean L) a b R := by
  refine ⟨fun z m => h.slices z (List.mem_filter.mp m).1,
    Nat.le_trans (filter_cost _ _ _) h.targets,
    fun x => Nat.le_trans (filter_cost _ _ _) (h.requests x),?_⟩
  intro x y
  rw [← h.exact]
  constructor
  · rintro ⟨z,m,k⟩
    exact ⟨z,(List.mem_filter.mp m).1,k⟩
  · rintro ⟨z,m,i,il,k⟩
    exact ⟨z,List.mem_filter.mpr ⟨m,decide_eq_true (by show 0 < z.cells.length; omega)⟩,i,il,k⟩

theorem all_indices {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val,by simp,?_⟩
  simp

theorem index_map (l : List A) (f : A → B) :
    ((List.finRange l.length).map (fun a => f (l.get a))) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i a b
    simp

theorem idx_unique [BEq A] [LawfulBEq A] {a b : A} {l : List A}
    (x : a ∈ l) (y : b ∈ l) (eq : l.idxOf a = l.idxOf b) : a = b := by
  induction l with
  | nil => simp at x
  | cons c l ih =>
    by_cases p : c = a
    · subst c
      by_cases q : a = b
      · exact q
      · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr q] at eq
    · by_cases q : c = b
      · subst c
        simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr p] at eq
      · apply ih
        · exact (List.mem_cons.mp x).resolve_left (Ne.symm p)
        · exact (List.mem_cons.mp y).resolve_left (Ne.symm q)
        · simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr p,beq_eq_false_iff_ne.mpr q] using eq

theorem weighted_sum (l : List A) (f g : A → Nat) (w : Nat)
    (h : ∀ a, a ∈ l → f a ≤ w*g a) :
    (l.map f).sum ≤ w*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun z m => h z (List.mem_cons_of_mem _ m))

def depth (s : Slice V) := s.cells.length.log2+1

abbrev Key (L : List (Slice V)) := Fin L.length × Cell

def stock (L : List (Slice V)) : List (Key L) :=
  (List.finRange L.length).flatMap (fun a =>
    (Dyadic.all (depth (L.get a)) 0).map (fun e => (a,e)))

theorem stored (L : List (Slice V)) (a : Fin L.length) (e : Cell)
    (m : e ∈ Dyadic.all (depth (L.get a)) 0) : (a,e) ∈ stock L :=
  List.mem_flatMap.mpr ⟨a,all_indices a,List.mem_map.mpr ⟨e,m,rfl⟩⟩

theorem stock_size (nonempty : ∀ z, z ∈ L → 0 < z.cells.length) :
    (stock L).length ≤ 4*width L := by
  simp only [stock,List.length_flatMap,List.length_map,width]
  rw [← index_map L (fun a => a.cells.length)]
  apply weighted_sum
  intro a _
  apply Segments.tree_words
  have k := Nat.log2_self_le (Nat.ne_of_gt (nonempty _ (L.get_mem a)))
  rw [depth,Nat.pow_succ]
  omega

def reserve (base : Nat) (L : List (Slice Nat)) (i : Fin L.length) (e : Cell) :=
  base+(stock L).idxOf (i,e)

theorem reserve_limit {L : List (Slice Nat)} {a : Fin L.length} {e : Cell} (base : Nat)
    (m : e ∈ Dyadic.all (depth (L.get a)) 0) :
    base ≤ reserve base L a e ∧ reserve base L a e < base+(stock L).length :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (List.idxOf_lt_length_of_mem (stored _ _ _ m)) _⟩

theorem reserve_unique {L : List (Slice Nat)} {a b : Fin L.length} {e f : Cell}
    {base : Nat} (m : e ∈ Dyadic.all (depth (L.get a)) 0)
    (k : f ∈ Dyadic.all (depth (L.get b)) 0) (eq : reserve base L a e = reserve base L b f) :
    a = b ∧ e = f :=
  by
  unfold reserve at eq
  have take := Nat.add_left_cancel eq
  exact Prod.mk.inj (idx_unique (stored _ _ _ m) (stored _ _ _ k) take)

end Reach.Contours
