module

public import Diameter.IntervalBill

@[expose] public section

namespace Diameter.Cluster
open TimeLine

variable {D F : Type} {P : Ports D} {o : Nat → D} {k n l m r i h : Nat}
  {xs : List (Row D F)} {jobs : List (Span (Row D F))}

abbrev Atlas (D F : Type) := Book (List (Row D F))

variable [DecidableEq D]

def prepare (P : Ports D) (n : Nat) :
    Nat → Nat → Nat → List (Row D F) → List (Span (Row D F)) → Meter (Atlas D F)
  | 0, l, r, xs, jobs =>
    let t := prep P n l r xs jobs
    ⟨.leaf t.out,t.work+1⟩
  | h+1, l, r, xs, jobs =>
    let t := prep P n l r xs jobs
    if r ≤ l+1 then ⟨.leaf t.out,t.work+1⟩ else
      let m := (l+r)/2
      let more := moving l r jobs
      let a := prepare P n h l m t.out more
      let b := prepare P n h m r t.out more
      ⟨.branch m a.out b.out,t.work+1+a.work+b.work⟩

theorem prepare_cost (p : Proper P k) (lt : l < r) (ok : Across P o n l r xs jobs)
    (h : Nat) : (prepare P n h l r xs jobs).work ≤
      units h l r xs.length jobs * overhead k n := by
  induction h generalizing l r xs jobs with
  | zero =>
    have cost := (prep_spec p lt ok).2.2
    exact Nat.le_trans cost (Nat.mul_le_mul_right _ (alone lt jobs 0 xs.length))
  | succ h ih =>
    obtain ⟨_,count,cost⟩ := prep_spec p lt ok
    simp only [prepare]
    split
    · exact Nat.le_trans cost (Nat.mul_le_mul_right _ (alone lt jobs _ _))
    let m := (l+r)/2
    have lm : l < m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    have left := ih lm (ok.descend p lt (by omega) (by omega))
    have right := ih mr (ok.descend p lt (by omega) (by omega))
    have combined := Nat.add_le_add (Nat.add_le_add cost left) right
    rw [←Nat.add_mul,←Nat.add_mul] at combined
    exact Nat.le_trans combined (Nat.mul_le_mul_right _ (children lm mr count))

def Served (P : Ports D) (o : D) (n h : Nat) (before : List (Row D F))
    (out : Meter (List (Row D F))) :=
  out.work ≤ h+1 ∧ out.out.length ≤ 2 ∧
    ∀ {b fee : Nat} {w : D → Meter Int} {v : D → Int} {f : F},
      reads w v fee → Balanced P v → State P o b w v f before →
      State P o (b+48*n*(h+1)) w v f out.out

omit [DecidableEq D] in
theorem State.relax {o : D} {b c : Nat} {w : D → Meter Int} {v : D → Int} {f : F}
    (ok : State P o b w v f xs) (le : b ≤ c) : State P o c w v f xs :=
  ⟨ok.shape,fun x m => Nat.le_trans (ok.short x m) le,ok.hit⟩

theorem leaf_served (p : Proper P k) (lo : l ≤ i) (hi : i < r)
    (unit : r ≤ l+1) (ok : Across P o n l r xs jobs) (h : Nat) :
    Served P (o i) n h (xs++now i jobs) (Meter.unit (prep P n l r xs jobs).out) := by
  obtain ⟨pass,_,_⟩ := prep_spec p (by omega) ok
  have s := (ok.expose lo hi).1
  have nr : moving l r jobs = [] := by
    rw [show r = l+1 by omega,TimeLine.unit]
  have a : now i (moving l r jobs) = [] := by rw [nr]; rfl
  rw [a,List.append_nil] at s
  have size : (prep P n l r xs jobs).out.length ≤ 2 := by
    obtain ⟨v,lt⟩ := ok.expose lo hi
    rw [a,List.append_nil] at v lt
    obtain ⟨_,bound,_⟩ := compress_spec p (xs:=base l r xs jobs) (ts:=[])
      (by rw [List.append_nil]; exact v) n (by omega)
    simpa only [prep,Meter.add_out,List.length_nil,Nat.mul_zero,Nat.zero_add] using bound
  refine ⟨by simp [Meter.unit],size,?_⟩
  intro b fee w v f read sk state
  have e := state.perm (move_perm lo hi xs jobs)
  have t := pass.state p read sk e
  rw [a,List.append_nil] at t
  apply t.relax
  rw [Nat.mul_succ]
  omega

theorem served_step {b : Meter (List (Row D F))}
    (p : Proper P k) (lo : l ≤ i) (hi : i < r) (ok : Across P o n l r xs jobs)
    (child : Served P (o i) n h ((prep P n l r xs jobs).out++now i (moving l r jobs)) b) :
    Served P (o i) n (h+1) (xs++now i jobs) (b.add 1) := by
  obtain ⟨cost,size,pass⟩ := child
  refine ⟨by rw [Meter.add_work]; omega,size,?_⟩
  intro a fee w v f read sk state
  have step := (prep_spec p (by omega) ok).1
  have first := step.state p read sk (state.perm (move_perm lo hi xs jobs))
  apply (pass read sk first).relax
  rw [Nat.mul_succ _ (h+1)]
  omega

theorem prepare_spec (p : Proper P k) (lo : l ≤ i) (hi : i < r)
    (ok : Across P o n l r xs jobs) (height : r-l ≤ 2^h) :
    Served P (o i) n h (xs++now i jobs) ((prepare P n h l r xs jobs).out.get i) := by
  induction h generalizing l r xs jobs with
  | zero =>
    rw [Nat.pow_zero] at height
    exact leaf_served p lo hi (by omega) ok _
  | succ h ih =>
    simp only [prepare]
    split
    · exact leaf_served p lo hi (by assumption) ok _
    rw [Nat.pow_succ] at height
    simp only [Book.get]
    split
    · apply served_step p lo hi ok
      exact ih lo (by assumption) (ok.descend p (by omega) (by omega) (by omega)) (by omega)
    apply served_step p lo hi ok
    exact ih (by omega) hi (ok.descend p (by omega) (by omega) (by omega)) (by omega)

end Diameter.Cluster
