module

public import Two.TapeSize

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I α : Type} {D : Context I} {l : I → List α} {rep : I → α → Cell}
  {m n : I → Nat}

theorem Item.length_le {i : Item l} : i.l.length ≤ (l i.i).length := by
  rw [i.eq]; simp

def Stream.length (h : Stream δ D m l rep) (small : Short D (fun i => (l i).length)) :
    Work δ D m (fun i => num (l i).length) := by
  let acc := fun (_ : I) (p : List α) => num p.length
  apply h.fold (acc:=acc) ((Word.int _ 0).read.weaken h.read.pos)
  have a := Access.item D l rep acc
  have y : Word δ (foldEnv D l rep acc) (fun i => i.l.length) :=
    ⟨foldEnv.value ..,(small.atCtx a).mono (fun i => by simp; exact Item.length_le)⟩
  exact y.succ.read.eq (by simp [acc])

def indexed (rep : I → α → Cell) (i : I) (p : α × Nat) := pair (rep i p.1) (num p.2)

def Stream.number (h : Stream δ D m l rep) (small : Short D (fun i => (l i).length)) :
    Stream δ D m (fun i => (l i).zipIdx) (indexed rep) := by
  let acc := fun i (p : List α) => pair (num p.length)
    (serial (indexed rep i) p.zipIdx.reverse)
  have v : Stream δ D m (fun i => (l i).zipIdx.reverse) (indexed rep) := by
    refine ⟨Work.right (a:=fun i => num (l i).length) ?_,by simpa using h.size⟩
    apply h.fold (acc:=acc) (((Word.int _ 0).read.both (Fast.nil _)).weaken h.read.pos)
    have a := Access.item D l rep acc
    have r := foldEnv.value (δ:=δ) D l rep acc
    unfold acc at r
    have y : Word δ (foldEnv D l rep acc) (fun i => i.l.length) :=
      ⟨r.left,(small.atCtx a).mono (fun i => by simp; exact Item.length_le)⟩
    have x := foldEnv.item (δ:=δ) D l rep acc
    exact (y.succ.read.both ((x.both y.read).both r.right)).eq
      (by intro i; simp [acc,indexed,List.zipIdx_append])
  simpa using v.reverse

theorem zipSplit (l : List α) (n : Nat) :
    ((l.zipIdx.filter (fun p => decide (p.2 < n))).map Prod.fst = l.take n) ∧
    ((l.zipIdx.filter (fun p => decide (n ≤ p.2))).map Prod.fst = l.drop n) := by
  have y := List.zipIdx_append (xs:=l.take n) (ys:=l.drop n) (k:=0)
  rw [List.take_append_drop,Nat.zero_add] at y
  have a : ∀ p ∈ (l.take n).zipIdx, p.2 < n := by
    rintro ⟨x,i⟩ m
    have := (List.mem_zipIdx m).2.1
    simp at this
    omega
  have b : ∀ p ∈ (l.drop n).zipIdx (l.take n).length, n ≤ p.2 := by
    rintro ⟨x,i⟩ m
    have h := List.mem_zipIdx m
    have t := h.1
    have w := h.2.1
    simp at t w; omega
  rw [y,List.filter_append,List.filter_append]
  have yes {xs : List (α × Nat)} {p : α × Nat → Bool} (e : ∀ x ∈ xs, p x = true) :
      xs.filter p = xs := List.filter_eq_self.mpr e
  have no {xs : List (α × Nat)} {p : α × Nat → Bool} (e : ∀ x ∈ xs, p x = false) :
      xs.filter p = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    have h := List.mem_filter.mp m
    simp [e i h.1] at h
  rw [yes (fun i m => decide_eq_true (a i m)),no (fun i m => decide_eq_false
    (Nat.not_lt_of_ge (b i m))),no (fun i m => decide_eq_false (Nat.not_le_of_gt (a i m))),
    yes (fun i m => decide_eq_true (b i m))]
  simp [List.zipIdx_map_fst]

def Stream.parts (h : Stream δ D m l rep) (small : Short D (fun i => (l i).length))
    (w : Word δ D (fun i => n i)) :
    Stream δ D m (fun i => (l i).take (n i)) rep ×
    Stream δ D m (fun i => (l i).drop (n i)) rep := by
  have f (b : Bool) := (h.number small).filter
    (fun i p => if b then decide (p.2 < n i) else decide (n i ≤ p.2)) (by
      intro J E e k a m r
      unfold indexed at r
      have x : Word δ E (fun j => (a j).2) :=
        ⟨r.right,(small.atCtx k).mono (by
          intro j; have := (List.mem_zipIdx (x:=(a j).1) (i:=(a j).2) (m j)).2.1
          simp at this ⊢; omega)⟩
      cases b
      · exact ((w.atCtx k).leNat x).iff (by simp)
      · exact (x.ltNat (w.atCtx k)).iff (by simp))
  have g (b : Bool) := (f b).map (fun _ => Prod.fst) rep (by
    intro J E e k a _ r; unfold indexed at r; exact r.left)
  constructor
  · have t := g true; simp only [↓reduceIte,(zipSplit _ _).1] at t; exact t
  · have t := g false; simp only [Bool.false_eq_true,ite_false,(zipSplit _ _).2] at t; exact t

end Two.Machine
