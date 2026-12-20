module

public import Interval.DirectStart

@[expose] public section

/-!
Proof-only choice of the ranking. The actual actions are functions of
w, the current state and the current edit only. This permits taking a
different ranking on every new interval between global resets.
-/
namespace Interval.Direct

variable {τ : Domain}

def poolTimes : Pool τ.T → Times τ
  | [] => []
  | i :: xs => i.l :: i.r :: poolTimes xs

def editTimes : List (Edit τ.T) → Times τ
  | [] => []
  | .put i :: es => i.l :: i.r :: editTimes es
  | .del _ :: es => editTimes es

def Covers (w : Params) (X : Times τ) (age : Nat) (es : List (Edit τ.T)) :=
  ∀ e ∈ es.take (w.n-age), Covered X e

variable {w : Params} {X : Times τ} {xs : Pool τ.T}
  {age : Nat} {e : Edit τ.T} {es : List (Edit τ.T)}

theorem poolTimes_ok (xs : Pool τ.T) :
    (poolTimes xs).length = 2*xs.length ∧ Seen (poolTimes xs) xs := by
  induction xs with
  | nil => exact ⟨rfl,by simp [Seen]⟩
  | cons i is ih =>
    refine ⟨by simp [poolTimes,ih.1,Nat.mul_succ],?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | old
    · simp [Known,poolTimes]
    have h := ih.2 _ old
    simp [Known,poolTimes,h.1,h.2]

theorem Covered.sub {Y : Times τ} (ok : Covered X e) (sub : X ⊆ Y) : Covered Y e := by
  cases e with
  | put i => exact ⟨sub ok.1,sub ok.2⟩
  | del => trivial

theorem editTimes_ok (es : List (Edit τ.T)) :
    (editTimes es).length ≤ 2*es.length ∧ ∀ e ∈ es, Covered (editTimes es) e := by
  induction es with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons e es ih =>
    cases e with
    | put i =>
      refine ⟨by rw [editTimes]; simp only [List.length_cons]; have := ih.1; omega,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | old
      · simp [editTimes,Covered,Known]
      exact (ih.2 _ old).sub (List.subset_cons_of_subset _ (List.subset_cons_of_subset _
        (List.Subset.refl _)))
    | del k =>
      refine ⟨by rw [editTimes,List.length_cons]; have := ih.1; omega,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | old
      · trivial
      · exact ih.2 _ old

theorem epoch_world (valid : Valid w.n xs) (es : List (Edit τ.T)) :
    ∃ X, World w X ∧ Seen X xs ∧ Covers w X 0 es := by
  obtain ⟨len,known⟩ := poolTimes_ok xs
  obtain ⟨size,plan⟩ := editTimes_ok (es.take w.n)
  refine ⟨poolTimes xs ++ editTimes (es.take w.n),?_,?_,?_⟩
  · rw [List.length_take] at size
    rw [World,List.length_append]
    have := valid.2.1
    omega
  · intro i m
    exact ⟨List.mem_append.mpr (.inl (known _ m).1),List.mem_append.mpr (.inl (known _ m).2)⟩
  · intro e m
    exact (plan _ m).sub (fun _ h => List.mem_append.mpr (.inr h))

theorem Covers.next (hold : Covers w X age (e :: es)) (young : age < w.n) :
    Covered X e ∧ Covers w X (age+1) es := by
  unfold Covers at hold
  rw [show w.n-age = w.n-(age+1)+1 by omega,List.take_succ_cons] at hold
  exact ⟨hold _ (List.mem_cons_self ..),fun _ h => hold _ (List.mem_cons_of_mem _ h)⟩

end Interval.Direct
