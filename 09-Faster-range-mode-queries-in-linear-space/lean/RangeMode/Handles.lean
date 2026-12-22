module

public import RangeMode.Witness
public import RangeMode.Expand

@[expose] public section

/-! Constant-size occurrence handles. They allow arbitrary candidate
keys, even keys absent from the input. -/
namespace RangeMode.Span
open Positions Thin Fringe

structure Handle where
  x : Nat
  off : Nat
  len : Nat

def handle (A : List Nat) (x : Nat) : Handle := ⟨x,base A x,A.count x⟩

def cell (h : Handle) : Mem := fun i =>
  if i = 0 then h.x else if i = 1 then h.off else (h.len : Int)

def load (m : Mem) : Handle := ⟨(m 0).toNat,(m 1).toNat,(m 2).toNat⟩

theorem load_eq {m : Mem} {h : Handle} (he : Agrees 3 m (cell h)) : load m = h := by
  rw [load,he 0 (by decide),he 1 (by decide),he 2 (by decide)]
  simp [cell]

def beyond (a : Access) (h : Handle) (p t : Nat) : Work Bool :=
  ⟨if t = 0 then false else
    if h.len < t then true else decide (p < a.atEnd (h.off + (t-1))),24⟩

/-- L is chosen so that n < 2^L. The sentinel at 2^L is always true. -/
def rank (a : Access) (L : Nat) (h : Handle) (p : Nat) :=
  Search.boundary (beyond a h p) L 0

theorem beyond_iff {A : List Nat} {a : Access} (ha : Correct A a) {p : Nat}
    (hp : p ≤ A.length) (x t : Nat) :
    (beyond a (handle A x) p t).val = true ↔ (A.take p).count x < t := by
  have hs := (List.take_sublist p A).count_le x
  dsimp only [beyond,handle]
  split
  · simp [*]
  split
  · simp only [true_iff]; omega
  · have he := ha.atEnd x (t-1) (by omega)
    rw [he,Nat.sub_add_cancel (by omega),decide_eq_true_eq]
    have h := Threshold.reach_spec (x := x) (f := t) hp
    omega

theorem rank_eq {A : List Nat} {a : Access} (ha : Correct A a) {p L : Nat}
    (hp : p ≤ A.length) (hL : A.length < 2^L) (x : Nat) :
    (rank a L (handle A x) p).val = (A.take p).count x := by
  have hl : (beyond a (handle A x) p 0).val = false := rfl
  have hs := Nat.le_trans ((List.take_sublist p A).count_le x) List.count_le_length
  have hu := (beyond_iff ha hp x (0+2^L)).mpr (by omega)
  have h := Search.boundary_spec (h := L) hl hu
  dsimp only at h
  have hv := (beyond_iff ha hp _ _).mp h.2.2.2
  have hn : ¬ (A.take p).count x < (rank a L (handle A x) p).val := by
    intro hh
    have he := (beyond_iff ha hp _ _).mpr hh
    rw [rank,h.2.2.1] at he
    contradiction
  unfold rank at *
  omega

def rankTime (L : Nat) := L*34+2

theorem rank_time (a : Access) (L : Nat) (h : Handle) (p : Nat) :
    (rank a L h p).time ≤ rankTime L :=
  Search.boundary_time (T := 24) (fun _ => Nat.le_refl _) L 0

def candidate (a : Access) (L l r : Nat) (h : Handle) : Work Best :=
  let u := rank a L h l
  let v := rank a L h r
  ⟨⟨h.x,v.val-u.val⟩,48+u.time+v.time⟩

def candTime (L : Nat) := 48 + rankTime L + rankTime L

theorem candidate_eq {A : List Nat} {a : Access} (ha : Correct A a)
    {l r L : Nat} (hl : l ≤ r) (hr : r ≤ A.length) (hL : A.length < 2^L) (x : Nat) :
    (candidate a L l r (handle A x)).val = ⟨x,freq A l r x⟩ := by
  simp only [candidate,rank_eq ha hr hL,rank_eq ha (Nat.le_trans hl hr) hL,
    count_diff A x hl,Nat.add_sub_cancel_left]
  rfl

theorem candidate_time (a : Access) (L l r : Nat) (h : Handle) :
    (candidate a L l r h).time ≤ candTime L :=
  Nat.add_le_add (Nat.add_le_add_left (rank_time _ _ _ _) _) (rank_time _ _ _ _)

def better (u v : Work Best) : Work Best :=
  ⟨if u.val.freq ≤ v.val.freq then v.val else u.val, u.time+v.time+20⟩

theorem better_freq (u v : Work Best) :
    (better u v).val.freq = max u.val.freq v.val.freq := by
  unfold better
  split <;> dsimp only <;> omega

theorem better_fits {f : Nat → Nat} {u v : Work Best}
    (hu : Fits f u.val) (hv : Fits f v.val) : Fits f (better u v).val := by
  unfold better
  split
  · exact hv
  · exact hu

def gather (f : Nat → Work Best) : Nat → Work Best
  | 0 => ⟨⟨0,0⟩,4⟩
  | n+1 => better (f n) (gather f n)

theorem gather_fits {n : Nat} {f : Nat → Work Best} {v : Nat → Nat}
    (h : ∀ i < n, Fits v (f i).val) : Fits v (gather f n).val := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact better_fits (h n (by omega)) (ih (fun i hi => h i (by omega)))

theorem gather_max {i n : Nat} (hi : i < n) (f : Nat → Work Best) :
    (f i).val.freq ≤ (gather f n).val.freq := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gather,better_freq]
    by_cases he : i = n
    · subst i; omega
    · have := ih (by omega)
      omega

theorem gather_time {n t : Nat} {f : Nat → Work Best}
    (ht : ∀ i < n, (f i).time ≤ t) : (gather f n).time ≤ 4+n*(t+20) := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    have hh := ih (fun i hi => ht i (by omega))
    have hg := ht n (by omega)
    simp only [gather,better,Nat.succ_mul]
    omega

end RangeMode.Span
