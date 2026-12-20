module

public import Interval.FastLayer

@[expose] public section

namespace Interval.Fast

structure Built where
  patch : Book
  work : Nat
deriving Repr

def build (d a : Nat) : Nat → Pool → Atlas → Built
  | _, [], s => ⟨reuse s, 1⟩
  | 0, i :: _, _ => ⟨.single (singleton d (limit d a) i), 1⟩
  | h+1, i :: is, s =>
      let xs := i :: is
      let m := a + 2^h
      let l := build d a h (low d m xs) s.left
      let r := build d m h (high d m xs) s.right
      let v := fix (makeTest d a h l.patch r.patch) d (limit d a) blank s.top
      ⟨.pair v.sheets l.patch r.patch, 1 + xs.length + v.visits + l.work + r.work⟩

def fee (h : Nat) : Nat := 40 * (h+1)

theorem fee_step (h : Nat) : fee (h+1) = fee h + 40 := Nat.mul_succ _ _

def Built.Valid (d a h : Nat) (p xs : Pool) (f : Fresh) (z : Built) : Prop :=
  ∃ A c, Layer d a h p f z.patch A c ∧ A.length = xs.length ∧
    z.work + c ≤ 1 + fee h * xs.length

theorem build_bill {h k nl nr wl wr cl cr c v : Nat}
    (eq : nl + nr = k) (hl : wl + cl ≤ 1 + fee h * nl)
    (hr : wr + cr ≤ 1 + fee h * nr) (hv : 1 + v + c ≤ 32 * k) :
    (1 + k + v + wl + wr) + (cl + cr + c) ≤ 1 + fee (h+1) * k := by
  have sum : fee h * k = fee h * nl + fee h * nr := by
    rw [← eq, Nat.mul_add]
  rw [fee_step, Nat.add_mul, sum]
  omega

theorem build_valid {d a h : Nat} {p xs : Pool} {f : Fresh} {s : Atlas}
    (zone : Zone d a h p) (base : Index d a h (baseOf f p) s)
    (perm : xs.Perm (batchOf f p)) :
    Built.Valid d a h p xs f (build d a h xs s) := by
  induction h generalizing a p xs s with
  | zero =>
    cases xs with
    | nil =>
      have no : batchOf f p = [] := List.perm_nil.mp perm.symm
      exact ⟨[], 0, trivial_layer no base, rfl, by simp [build]⟩
    | cons i is =>
      have m : i ∈ p := (List.mem_filter.mp (perm.subset (List.mem_cons_self ..))).1
      have key := zone.starts i m
      have single := zone.single m
      rw [single] at perm ⊢
      refine ⟨[i.r], _, ⟨?_, singleton_ok zone.width i f, rfl⟩, ?_, ?_⟩
      · simpa [Anchored] using key
      · have size := perm.length_eq
        have small := (List.filter_sublist (p := f) (l := [i])).length_le
        unfold batchOf at size
        simp only [List.length_cons, List.length_nil] at *
        omega
      · have cap : slack (limit d a) (scan [i]) (imageOf [i] [i.r]) ≤ 4 := Nat.sub_le _ _
        simp only [build, fee, bank, List.length_cons, Nat.mul_succ]
        omega
  | succ h ih =>
    cases xs with
    | nil =>
      have no : batchOf f p = [] := List.perm_nil.mp perm.symm
      exact ⟨[], 0, trivial_layer no base, rfl, by simp [build]⟩
    | cons i is =>
      let m := a + 2^h
      let xs := i :: is
      have pl : (low d m xs).Perm (batchOf f (low d m p)) := by
        rw [← batch_low]; exact perm.filter _
      have pr : (high d m xs).Perm (batchOf f (high d m p)) := by
        rw [← batch_high]; exact perm.filter _
      have il := base.left
      have ir := base.right
      rw [base_low] at il
      rw [base_high] at ir
      obtain ⟨L, cl, le, ll, lb⟩ := ih zone.lo il pl
      obtain ⟨R, cr, re, rl, rb⟩ := ih zone.hi ir pr
      have len : (L ++ R).length = xs.length := by
        rw [List.length_append, ll, rl, parts_length]
      have pos : 0 < (L ++ R).length := by rw [len]; exact Nat.succ_pos _
      have facts := (combine_facts zone le re).build (base := s.top)
      rw [zone.order.parts] at facts
      have paid := facts base.root pos
      refine ⟨L ++ R, cl + cr + bank (limit d a) p (L ++ R), ?_, len, ?_⟩
      · rw [build]
        exact ⟨anchored_append (Nat.le_add_right ..) le.above re.above, paid.good,
          L, R, cl, cr, le, re, rfl, rfl⟩
      · have bill := paid.bill
        rw [len] at bill
        rw [build]
        exact build_bill (parts_length d m xs) lb rb bill

end Interval.Fast
