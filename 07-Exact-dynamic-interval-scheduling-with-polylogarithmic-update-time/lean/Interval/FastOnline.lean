module

public import Interval.FastSpace

@[expose] public section

/-!
Each edit contributes one counter slot. Work in blocks is amortized
quadratic in word width, while individual peak usage is at most linear
in the product of width and capacity.
-/
namespace Interval.Fast

def budget (d : Nat) := 512 * (d+1)^2

theorem rates (d : Nat) :
    factor d + 1 ≤ budget d ∧
    reserve d 0 + factor d + 2 * (d+2+1) + 1 ≤ budget d ∧
    factor d * (d+2) + 2 * (d+2+1) + 1 ≤ budget d ∧ d+6 ≤ budget d := by
  have low : d+1 ≤ (d+1)^2 := by
    simpa using Nat.pow_le_pow_right (n := d+1)
      (Nat.succ_pos _) (show 1 ≤ 2 by decide)
  have f : factor d + 2 ≤ 84 * (d+1) := by have := factor_le d; omega
  have cap := Nat.mul_le_mul f (show d+2 ≤ 2*(d+1) by omega)
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_two, Nat.add_mul] at cap
  have res : reserve d 0 ≤ 168*(d+1)^2 := by
    unfold reserve
    rw [Nat.sub_zero, Nat.mul_comm]
    have h := Nat.mul_le_mul_left (factor d + 2) (show d+1 ≤ d+2 by omega)
    rw [Nat.add_mul (factor d) 2 (d+2)] at h
    omega
  unfold budget
  omega

def stage (d : Nat) (s : Frames) : Edit → Update
  | .put i => carry d 0 [i] s
  | .del k =>
    match pop d k s with
    | none => ⟨s, 1⟩
    | some (_, u) =>
      let v := carry d 0 [] u.frames
      ⟨v.frames, u.work + v.work⟩

def openEpoch (d : Nat) (p : Pool) : Update := push d (d+1) p []

def rebase (d : Nat) (s : Frames) : Update :=
  let xs := members s
  let u := openEpoch d xs
  ⟨u.frames, 1 + s.length + xs.length + u.work⟩

structure Represents (d age : Nat) (s : Frames) (pool : Pool) (credits : Nat) : Prop where
  layout : Layout d 0 s
  room : weight s = 2^(d+1) + age
  sound : ∃ p c, Chain d 0 s p c ∧ p.Perm pool ∧ credits = c + fund d s

variable {d age c : Nat} {xs ys : Pool} {s : Frames}

theorem Represents.answer (r : Represents d age s xs c) : Optimal xs 0 (report s) := by
  obtain ⟨p, _, good, perm, _⟩ := r.sound
  exact good.answer.perm perm

theorem Represents.perm (r : Represents d age s xs c) (perm : xs.Perm ys) :
    Represents d age s ys c := by
  obtain ⟨p, a, good, q, same⟩ := r.sound
  exact ⟨r.layout, r.room, p, a, good, q.trans perm, same⟩

theorem Represents.contents (r : Represents d age s xs c) : (members s).Perm xs := by
  obtain ⟨p, _, good, perm, _⟩ := r.sound
  exact good.perm.trans perm

theorem open_ok (fit : FitsWord d xs) (size : xs.length ≤ 2^d) :
    ∃ c, Represents d 0 (openEpoch d xs).frames xs c ∧
      (openEpoch d xs).work + c ≤ 2 + factor d * xs.length := by
  obtain ⟨q, c, good, perm, len, bill⟩ := push_ok (d := d) (xs := xs) (d+1)
    (s := []) (p := []) (c := 0) ⟨rfl, rfl⟩ (by simpa using fit)
  rw [List.append_nil] at perm
  refine ⟨c, ⟨?_, ?_, q, c, good, perm, ?_⟩, ?_⟩
  · exact ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_trans (Nat.le_of_eq len) (Nat.le_trans size
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))), True.intro⟩
  · simp [openEpoch, push, weight]
  · simp [openEpoch, push, fund, reserve]
  · simpa [openEpoch] using bill

theorem rebase_ok (fit : FitsWord d xs) (size : xs.length ≤ 2^d)
    (r : Represents d age s xs c) :
    ∃ c', Represents d 0 (rebase d s).frames xs c' ∧
      (rebase d s).work + c' ≤ budget d * (xs.length + 1) ∧
      (rebase d s).work ≤ 90 * scale d xs.length := by
  have cap := r.layout.length
  have perm := r.contents
  obtain ⟨c', same, bill⟩ := open_ok (fit.perm perm.symm)
    (Nat.le_trans (Nat.le_of_eq perm.length_eq) size)
  refine ⟨c', same.perm perm, ?_⟩
  have small := (rates d).2.2.2
  have wide := Nat.mul_le_mul_right xs.length (rates d).1
  rw [Nat.add_mul, Nat.one_mul] at wide
  rw [perm.length_eq] at bill
  have rate := scale_factor d xs.length
  rw [Nat.mul_succ] at rate
  have := scale_le d xs.length
  simp only [rebase, perm.length_eq, Nat.mul_succ]
  omega

theorem transient {d n c k m u : Nat}
    (len : k ≤ d+2) (size : m ≤ n)
    (bill : u ≤ c + 2 + factor d * m + k * (1+m)) :
    u ≤ c + 86 * scale d n := by
  have a := scale_le d n
  have b := Nat.le_trans (Nat.mul_le_mul_left (factor d) (show m ≤ n+1 by omega))
    (scale_factor d n)
  have v := Nat.le_trans (Nat.mul_le_mul len (Nat.add_le_add_left size 1)) (scale_len d n)
  omega

theorem Represents.stage_ok {w : Params} {e : Edit}
    (r : Represents w.w age s xs c) (v : Valid w.n xs) (b : Bounded w xs)
    (a : Allowed w xs e) (young : age < w.n) :
    ∃ c', Represents w.w (age+1) (stage w.w s e).frames (applyEdit xs e) c' ∧
      1 + (stage w.w s e).work + c' ≤ c + budget w.w ∧
      usage s + 1 + (stage w.w s e).work ≤ 600 * scale w.w w.n := by
  obtain ⟨p, cp, ch, perm, credits⟩ := r.sound
  have len := r.layout.length
  have cap := (r.layout.age r.room).2
  have weightCap := r.room
  have after := word_of_valid (valid_edit v a.1) (bounded_edit b a)
  have fit := word_of_valid v b
  have live := ch.resident r.layout r.room (Nat.le_of_lt young)
    (Nat.le_trans (Nat.le_of_eq perm.length_eq) v.2.1)
  have bound := (valid_edit v a.1).2.1
  have room : 2^0 + weight s < 2^(w.w + 2) := by
    have := w.fits
    rw [Nat.pow_zero, show w.w + 2 = w.w+1+1 by omega, Nat.pow_succ 2 (w.w+1),
      Nat.pow_succ 2 w.w]
    rw [Nat.pow_succ] at weightCap
    omega
  have point := scale_le w.w w.n
  cases e with
  | put i =>
    have pm : ([i] ++ p).Perm (applyEdit xs (.put i)) := .cons i perm
    obtain ⟨layout, wt, q, cq, good, pm', bill, temp⟩ :=
      carry_ok (ch.older (Nat.zero_le _)) r.layout (after.perm pm.symm) (by simp) room
    have right : weight (carry w.w 0 [i] s).frames = 2^(w.w+1) + (age+1) := by
      rw [wt, Nat.pow_zero]
      omega
    refine ⟨_, ⟨layout, right, q, cq, good, pm'.trans pm, rfl⟩, ?_⟩
    have non := transient (show s.length ≤ w.w+2 by omega)
      (Nat.le_trans (Nat.le_of_eq pm.length_eq) bound) temp
    have := (rates w.w).2.1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at bill
    simp only [stage]
    omega
  | del k =>
    have m := (perm.symm.map Job.key).subset a.1
    obtain ⟨i, u, cq, got, _, _, good, bill, shr⟩ :=
      pop_ok ch (fit.perm perm.symm).1 m
    obtain ⟨lay, wt, fundLe⟩ := shr.save r.layout
    have pm : ([] ++ without p k).Perm (applyEdit xs (.del k)) := without_perm k perm
    have space : 2^0 + weight u.frames < 2^(w.w + 2) := by rw [wt]; exact room
    obtain ⟨layout, wt', q, cn, link, pm', amount, temp⟩ :=
      carry_ok (r := 0) good lay (after.perm pm.symm) (by simp) space
    have right : weight (carry w.w 0 [] u.frames).frames = 2^(w.w+1) + (age+1) := by
      rw [wt', wt, Nat.pow_zero]
      omega
    rw [stage, got]
    refine ⟨_, ⟨layout, right, q, cn, link, pm'.trans pm, rfl⟩, ?_⟩
    have non := transient (show u.frames.length ≤ w.w+2 by rw [shr.length]; omega)
      (Nat.le_trans (Nat.le_of_eq pm.length_eq) bound) temp
    have peak := Nat.le_trans (Nat.mul_le_mul_left (factor w.w)
      (show s.length ≤ w.n+1 by omega)) (scale_factor w.w w.n)
    have := Nat.mul_le_mul_left (factor w.w) (show s.length ≤ w.w+2 by omega)
    have := (rates w.w).2.2.1
    simp only [List.length_nil, Nat.mul_zero, shr.length] at amount
    try simp only
    omega

end Interval.Fast
