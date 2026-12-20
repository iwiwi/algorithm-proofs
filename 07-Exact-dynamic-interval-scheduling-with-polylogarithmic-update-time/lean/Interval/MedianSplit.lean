module

public import Interval.CollectRuns

@[expose] public section

/-!
An executable structural charge for median splitting of an ordered
vector of adjacent instructions. Three lists hold the interior run
boundaries of the two old maps and the updated base. An implicit
uniform source has no interior boundaries. The charge models balanced
tree operations, independent of evaluating these list filters.
-/
namespace Interval.Retention

structure Sources where
  prior : List Nat
  sparse : List Nat
  base : List Nat

namespace Sources

def runs (s : Sources) := 3+s.prior.length+s.sparse.length+s.base.length
def clip (s : Sources) (f : Nat → Bool) : Sources :=
  ⟨s.prior.filter f, s.sparse.filter f, s.base.filter f⟩
def left (s : Sources) (x : Nat) := s.clip (fun y => decide (y < x))
def right (s : Sources) (x : Nat) := s.clip (fun y => decide (x < y))

theorem divide (z : List Nat) (x : Nat) :
    (z.filter (fun y => decide (y < x))).length+
    (z.filter (fun y => decide (x < y))).length ≤ z.length := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons a z ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem split_cost (s : Sources) (x : Nat) :
    (s.left x).runs + (s.right x).runs ≤ s.runs + 3 := by
  have p := divide s.prior x
  have m := divide s.sparse x
  have b := divide s.base x
  simp only [left,right,clip,runs]
  omega

/-- k instructions have k-1 dividing cuts. -/
def trace : Nat → Sources → List Nat → Nat
  | 0, _, _ => 1
  | _+1, _, [] => 1
  | f+1, s, a::z =>
    let i := z.length/2
    let cuts := a::z
    let pivot := cuts[i]?.getD a
    trace f (s.left pivot) (cuts.take i) +
    trace f (s.right pivot) (cuts.drop (i+1)) +
    logBill (cuts.length+1) s.runs

theorem cost_model (s : Sources) (cuts : List Nat) (f : Nat) (cap : cuts.length ≤ f) :
    Bulk (cuts.length+1) s.runs (trace f s cuts) := by
  induction f generalizing cuts s with
  | zero =>
    have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap)
    subst cuts
    exact .one _
  | succ f ih =>
    cases cuts with
    | nil => exact .one _
    | cons a z =>
      let i := z.length/2
      let p := (a::z)[i]?.getD a
      let u := (a::z).take i
      let v := (a::z).drop (i+1)
      have l : u.length = i := by simp [u]; unfold i; omega
      have r : v.length = z.length-i := by simp [v]
      have eq : u.length+1+(v.length+1) = (a::z).length+1 := by
        rw [l,r,List.length_cons]
        unfold i
        omega
      rw [List.length_cons] at cap
      have left := ih (s.left p) u (by rw [l]; unfold i; omega)
      have right := ih (s.right p) v (by rw [r]; omega)
      have t := Bulk.join left right (by rw [l,r]; unfold i; omega)
        (by rw [l,r]; unfold i; omega) (s.split_cost p)
      rw [eq] at t
      exact t

def cost (s : Sources) (cuts : List Nat) := trace cuts.length s cuts

theorem bounds (s : Sources) (cuts : List Nat) :
    let k := cuts.length+1
    s.cost cuts ≤ 4096*k + 4*mass (k*s.runs) ∧
    s.cost cuts ≤ k*(3+(s.runs+4*k+2).log2) := by
  have t : Bulk (cuts.length+1) s.runs (s.cost cuts) :=
    cost_model s cuts _ (Nat.le_refl _)
  have u := t.by_height _ (Nat.le_refl _)
  refine ⟨t.bound,?_⟩
  have eq (a : Nat) : 1+(a+2) = 3+a := by omega
  rw [eq] at u
  exact Nat.le_trans (Nat.le_add_right ..) u

end Sources
end Interval.Retention
