module

public import Interval.Layer

@[expose] public section

namespace Interval

def leafTest (i : Job) : Test := fun a b =>
  if b ≤ i.l then .paint (some ⟨1, i.r⟩)
  else if i.l < a then .paint none
  else .divide

theorem leaf_cert (i : Job) (B : Nat) (f : Fresh) :
    Certified B ((Page.flat none).get 0 B) (Label [i] f (imageOf [i] [i.r]))
      (fun x => x = i.l) (leafTest i) := by
  intro a b _ _
  unfold leafTest
  split
  next h =>
    rw [Justified]
    intro x _ xb
    have pos := i.pos
    have l : x ≤ i.l := by omega
    simp [Label, scan, imageOf, l, Nat.not_le_of_gt pos, Out.add]
  next h =>
    split
    next v =>
      rw [Justified]
      intro x ax _
      simp [Label, Clean, chosen, show ¬x ≤ i.l by omega]
    next v => exact ⟨i.l, by omega, by omega, rfl⟩

theorem single_cost (x B : Nat) : Score.tally (fun i => i = x) 0 B ≤ 1 := by
  have cost := Score.telescope (p := fun i => i = x)
    (f := fun i => if i ≤ x then 1 else 0) (Nat.zero_le B) (by
      intro a _ _
      try simp only
      repeat' first | split | omega)
  simp at cost
  omega

def singletonPage (d B : Nat) (i : Job) : Repair := bisect (leafTest i) d 0 B (.flat none)

theorem paid_leaf {d B : Nat} (hb : B < 2^d) (i : Job) (f : Fresh) :
    Paid d B [i] f [i.r] (nodeCost d) (singletonPage d B i) := by
  have v := (leaf_cert i B f).sound hb (by trivial)
  refine ⟨⟨v.ok, fun x xb => v.holds x (Nat.zero_le _) xb⟩, ?_⟩
  have one := Nat.mul_le_mul_left d (single_cost i.l B)
  have cap : slack B (scan [i]) (imageOf [i] [i.r]) ≤ 4 := Nat.sub_le _ _
  have four := Nat.mul_le_mul_left d cap
  have := v.paid
  unfold singletonPage credit nodeCost
  omega

structure Built where
  patch : Patch
  work : Nat
deriving Repr

def build (d a : Nat) : Nat → Pool → Stack → Built
  | _, [], _ => ⟨.empty, 1⟩
  | 0, i :: _, _ =>
      let v := singletonPage d (limit d a) i
      ⟨.one v.page, 1 + v.visits⟩
  | h+1, i :: is, s =>
      let xs := i :: is
      let m := a + 2^h
      let l := build d a h (low d m xs) (sl s)
      let r := build d m h (high d m xs) (sr s)
      let v := bisect (makeTest d a h s l.patch r.patch) d 0 (limit d a) (.flat none)
      ⟨.pair v.page l.patch r.patch, 1 + xs.length + v.visits + l.work + r.work⟩

def rate (d : Nat) : Nat := nodeCost d + 8
def fee (d h : Nat) : Nat := rate d * (h+1)

theorem fee_step (d h : Nat) : fee d (h+1) = fee d h + rate d :=
  Nat.mul_succ _ _

def Built.Valid (d a h : Nat) (p xs : Pool) (f : Fresh) (z : Built) : Prop :=
  ∃ A c, Layer d a h p f z.patch A c ∧ A.length = xs.length ∧
    z.work + c ≤ 1 + fee d h * xs.length

theorem build_bill {d h k nl nr wl wr cl cr c v : Nat} (nonzero : 0 < k)
    (eq : nl + nr = k) (hl : wl + cl ≤ 1 + fee d h * nl)
    (hr : wr + cr ≤ 1 + fee d h * nr) (hv : 1 + v + c ≤ nodeCost d * k) :
    (1 + k + v + wl + wr) + (cl + cr + c) ≤ 1 + fee d (h+1) * k := by
  have sum : fee d h * k = fee d h * nl + fee d h * nr := by
    rw [← eq, Nat.mul_add]
  rw [fee_step, Nat.add_mul, sum]
  unfold rate
  rw [Nat.add_mul]
  omega

theorem build_valid {d a h : Nat} {p xs : Pool} {f : Fresh} {s : Stack}
    (zone : Zone d a h p) (base : Index d a h (baseOf f p) s)
    (perm : xs.Perm (batchOf f p)) :
    Built.Valid d a h p xs f (build d a h xs s) := by
  induction h generalizing a p xs s with
  | zero =>
    cases xs with
    | nil =>
      have no : batchOf f p = [] := List.perm_nil.mp perm.symm
      exact ⟨[], 0, Layer.trivial_layer _ _ _ no, rfl, by simp [build]⟩
    | cons i is =>
      have m : i ∈ p := (List.mem_filter.mp (perm.subset (List.mem_cons_self ..))).1
      have key := zone.starts i m
      have single := zone.single m
      rw [single] at perm ⊢
      have paid := paid_leaf zone.width i f
      refine ⟨[i.r], _, ⟨?_, paid.correct, rfl⟩, ?_, ?_⟩
      · simpa [Anchored] using key
      · have size := perm.length_eq
        have small := (List.filter_sublist (p := f) (l := [i])).length_le
        unfold batchOf at size
        simp only [List.length_cons, List.length_nil] at *
        omega
      · have bill := paid.bill
        simp only [build, fee, rate, List.length_cons, Nat.mul_succ]
        omega
  | succ h ih =>
    cases xs with
    | nil =>
      have no : batchOf f p = [] := List.perm_nil.mp perm.symm
      exact ⟨[], 0, Layer.trivial_layer _ _ _ no, rfl, by simp [build]⟩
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
      have paid := (zone.joinFacts base le re).build zone.width pos
      rw [zone.order.parts] at paid
      refine ⟨L ++ R, cl + cr + credit d (limit d a) p (L ++ R), ?_, len, ?_⟩
      · rw [build]
        exact ⟨anchored_append (Nat.le_add_right ..) le.above re.above, paid.correct,
          L, R, cl, cr, le, re, rfl, rfl⟩
      · have bill := paid.bill
        rw [len] at bill
        rw [build]
        exact build_bill (Nat.succ_pos _) (parts_length d m xs) lb rb bill

end Interval
