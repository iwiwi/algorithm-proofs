module

public import Std

@[expose] public section

/-!
# Traces on Boolean coordinates

Dimension at most d means that every shattered list of distinct valid
coordinates has length at most d. We use a polynomial version of the
trace bound, with the same exponent and a simple constant.
-/

namespace Diameter.Trace

variable {X Y : Type} {bit : X → Nat → Bool} {other : Y → Nat → Bool}
  {x y : X} {xs : List X} {ys : List Y} {k d : Nat} {ls : List Nat}

def Agree (bit : X → Nat → Bool) (k : Nat) (x y : X) :=
  ∀ i, i < k → bit x i = bit y i

def Full (bit : X → Nat → Bool) (xs : List X) (ls : List Nat) :=
  ∀ z : Nat → Bool, ∃ x ∈ xs, ∀ i ∈ ls, bit x i = z i

def Dim (bit : X → Nat → Bool) (xs : List X) (k d : Nat) :=
  ∀ ls, ls.Nodup → (∀ i ∈ ls, i < k) → Full bit xs ls → ls.length ≤ d

theorem Agree.symm (a : Agree bit k x y) : Agree bit k y x :=
  fun _ h => (a _ h).symm

theorem Agree.extend (a : Agree bit k x y) (b : bit x k = bit y k) :
    Agree bit (k+1) x y := by
  intro i hi
  by_cases eq : i = k
  · subst i; exact b
  exact a i (by omega)

theorem Dim.pull (h : Dim bit xs k d) (small : ∀ y ∈ ys,
    ∃ x ∈ xs, ∀ i, i < k → other y i = bit x i) : Dim other ys k d := by
  intro ls nd valid full
  apply h ls nd valid
  intro z
  obtain ⟨y,m,eq⟩ := full z
  obtain ⟨x,n,same⟩ := small _ m
  exact ⟨x,n,fun i hi => (same i (valid i hi)).symm.trans (eq i hi)⟩

theorem Dim.down (h : Dim bit xs (k+1) d) : Dim bit xs k d :=
  fun ls nd bound => h ls nd (fun _ m => Nat.lt_succ_of_lt (bound _ m))

theorem Dim.sub (h : Dim bit xs k d) {zs : List X} (s : zs ⊆ xs) : Dim bit zs k d :=
  h.pull fun _ m => ⟨_,s m,fun _ _ => rfl⟩

theorem Dim.zero (h : Dim bit xs k 0) (a : x ∈ xs) (b : y ∈ xs) : Agree bit k x y := by
  intro i ik
  by_cases eq : bit x i = bit y i
  · exact eq
  have full : Full bit xs [i] := by
    intro z
    by_cases e : bit x i = z i
    · exact ⟨x,a,by simp [e]⟩
    have t : bit y i = z i := by
      cases g : bit x i <;> cases f : bit y i <;> cases j : z i <;> simp_all
    exact ⟨y,b,by simp [t]⟩
  have := h [i] (by simp) (by simpa) full
  simp at this

/-- A projection that appears with both last-coordinate extensions. -/
def Double (bit : X → Nat → Bool) (xs : List X) (k : Nat)
    (z : Nat → Bool) :=
  ∀ b : Bool, ∃ x ∈ xs, bit x k = b ∧ ∀ i, i < k → bit x i = z i

theorem Dim.duplicate (h : Dim bit xs (k+1) (d+1))
    (copies : ∀ y ∈ ys, Double bit xs k (other y)) : Dim other ys k d := by
  intro ls nd bound full
  have notin : k ∉ ls := fun m => Nat.lt_irrefl k (bound k m)
  have hit : Full bit xs (k::ls) := by
    intro z
    obtain ⟨y,m,e⟩ := full z
    obtain ⟨x,b,c,eq⟩ := copies _ m (z k)
    refine ⟨x,b,?_⟩
    intro i mi
    rcases List.mem_cons.mp mi with t|t
    · subst i; exact c
    exact (eq i (bound i t)).trans (e i t)
  have all : ∀ i ∈ k::ls, i < k+1 := by
    intro i m
    rcases List.mem_cons.mp m with rfl|e
    · omega
    exact Nat.lt_succ_of_lt (bound _ e)
  exact Nat.le_of_succ_le_succ (h _ (List.nodup_cons.mpr ⟨notin,nd⟩) all hit)

def Distinct (bit : X → Nat → Bool) (k : Nat) (xs : List X) :=
  xs.Pairwise fun x y => ¬Agree bit k x y

def Paired (bit : X → Nat → Bool) (xs : List X) (k : Nat) (x : X) :=
  bit x k = true ∧ ∃ y ∈ xs, bit y k = false ∧ Agree bit k x y

theorem Paired.double (a : Paired bit xs k x) (m : x ∈ xs) : Double bit xs k (bit x) := by
  obtain ⟨on,y,b,off,s⟩ := a
  intro z
  cases z with
  | true => exact ⟨x,m,on,fun _ _ => rfl⟩
  | false => exact ⟨y,b,off,s.symm⟩

theorem same_status (mx : x ∈ xs) (my : y ∈ xs)
    (e : Paired bit xs k x ↔ Paired bit xs k y) (same : Agree bit k x y) :
    Agree bit (k+1) x y := by
  apply same.extend
  cases p : bit x k <;> cases q : bit y k
  · rfl
  · exact Bool.noConfusion (p.symm.trans (e.mpr ⟨q,x,mx,p,same.symm⟩).1)
  · exact Bool.noConfusion (q.symm.trans (e.mp ⟨p,y,my,q,same⟩).1)
  · rfl

theorem projected (dist : Distinct bit (k+1) xs) {zs : List X} (s : zs.Sublist xs)
    (status : ∀ x ∈ zs, ∀ y ∈ zs, Paired bit xs k x ↔ Paired bit xs k y) :
    Distinct bit k zs :=
  (List.Pairwise.sublist s dist).imp_of_mem
    fun a b ne e => ne (same_status (s.subset a) (s.subset b) (status _ a _ b) e)

theorem one (all : ∀ x ∈ xs, ∀ y ∈ xs, Agree bit k x y)
    (ne : Distinct bit k xs) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      exact ((List.pairwise_cons.mp ne).1 y (by simp)
        (all x (by simp) y (by simp))).elim

theorem step_poly (k d : Nat) :
    (k+1)^(d+1)+(k+1)^d ≤ (k+2)^(d+1) := by
  rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)

theorem filter_count (p : X → Bool) (xs : List X) :
    (xs.filter p).length+(xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

/-- The number of distinct traces is at most (k+1)^d. -/
theorem bound (h : Dim bit xs k d) (ne : Distinct bit k xs) : xs.length ≤ (k+1)^d := by
  induction k generalizing d xs with
  | zero => simpa using one (fun _ _ _ _ _ _ => by omega) ne
  | succ k ih =>
    cases d with
    | zero => simpa using one (fun _ a _ b => h.zero a b) ne
    | succ d =>
      classical
      let p := fun x => decide (Paired bit xs k x)
      let both := xs.filter p
      let rest := xs.filter (fun x => !p x)
      have bp : ∀ x ∈ both, Paired bit xs k x :=
        fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
      have rp : ∀ x ∈ rest, ¬Paired bit xs k x := by
        intro x m
        simpa [p] using (List.mem_filter.mp m).2
      have bs : both.Sublist xs := List.filter_sublist
      have rs : rest.Sublist xs := List.filter_sublist
      have b := ih (h.duplicate (other:=bit) (ys:=both)
        (fun _ m => (bp _ m).double (bs.subset m)))
        (projected ne bs (fun _ u _ v => iff_of_true (bp _ u) (bp _ v)))
      have r := ih (h.down.sub rs.subset)
        (projected ne rs (fun _ u _ v => iff_of_false (rp _ u) (rp _ v)))
      have eq : both.length + rest.length = xs.length := filter_count p xs
      change xs.length ≤ (k+2)^(d+1)
      have := step_poly k d
      omega

end Diameter.Trace
