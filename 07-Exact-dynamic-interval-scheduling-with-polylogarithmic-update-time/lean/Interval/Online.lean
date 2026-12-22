module

public import Interval.Counter

@[expose] public section

/-!
A counter for puts sits above the epoch base. The outer clock counts *all*
edits for space reclamation. A new epoch starts after n edits. Neither
counter needs information about future operations.
-/
namespace Interval

def budget (d : Nat) := 512 * (d+1)^3

theorem rates (d : Nat) :
    factor d + 1 ≤ budget d ∧
    reserve d 0 + factor d + 2 * (d+2+1) + 1 ≤ budget d ∧
    factor d * (d+2) + 1 ≤ budget d ∧ d+6 ≤ budget d := by
  let x := d + 1
  have h1 : 1 ≤ x := Nat.succ_pos _
  have h2 : x ≤ x^2 := by
    simpa using! Nat.pow_le_pow_right (n := x) h1 (show 1 ≤ 2 by decide)
  have h3 : x^2 ≤ x^3 := Nat.pow_le_pow_right h1 (by decide)
  have core : factor d ≤ 98 * x^2 := by
    have h := Nat.mul_le_mul (show rate d ≤ 48*x by unfold rate nodeCost x; omega)
      (show height d + 1 ≤ 2*x by unfold height x; omega)
    have eq : 48*x*(2*x) = 96*x^2 := by
      rw [Nat.mul_mul_mul_comm, Nat.pow_two]
    rw [eq] at h
    unfold factor fee
    omega
  have f : factor d + 2 ≤ 100 * x^2 := by omega
  have cap := Nat.mul_le_mul f (show d+2 ≤ 2*x by unfold x; omega)
  have eq : 100*x^2*(2*x) = 200*x^3 := by
    rw [Nat.mul_mul_mul_comm, Nat.pow_succ x 2]
  rw [eq, Nat.add_mul] at cap
  have res : reserve d 0 ≤ 200*x^3 := by
    unfold reserve
    rw [Nat.sub_zero, Nat.mul_comm]
    have h := Nat.mul_le_mul_left (factor d + 2) (show d+1 ≤ d+2 by omega)
    rw [Nat.add_mul (factor d) 2 (d+2)] at h
    omega
  unfold budget
  dsimp [x] at *
  omega

def stage (d : Nat) (s : Frames) : Edit → Update
  | .put i => carry d 0 [i] s
  | .del k =>
    match pop d k s with
    | none => ⟨s, 1⟩
    | some (_, u) => u

def openEpoch (d : Nat) (p : Pool) : Update := push d (d+1) p []

def rebase (d : Nat) (s : Frames) : Update :=
  let xs := members s
  let u := openEpoch d xs
  ⟨u.frames, 1 + s.length + xs.length + u.work⟩

structure Represents (d age : Nat) (s : Frames) (pool : Pool) (credits : Nat) : Prop where
  layout : Layout d 0 s
  room : weight s ≤ 2^(d+1) + age
  sound : ∃ p c, Chain d s p c ∧ p.Perm pool ∧ credits = c + bank d s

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
    (s := []) (p := []) (c := 0) ⟨rfl, rfl⟩ (by simpa using! fit)
  rw [List.append_nil] at perm
  refine ⟨c, ⟨?_, ?_, q, c, good, perm, ?_⟩, ?_⟩
  · exact ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_trans (Nat.le_of_eq len) (Nat.le_trans size
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))), True.intro⟩
  · simp [openEpoch, push, weight]
  · simp [openEpoch, push, bank, reserve]
  · simpa [openEpoch] using! bill

theorem rebase_ok (fit : FitsWord d xs) (size : xs.length ≤ 2^d)
    (r : Represents d age s xs c) :
    ∃ c', Represents d 0 (rebase d s).frames xs c' ∧
      (rebase d s).work + c' ≤ budget d * (xs.length + 1) := by
  have cap := r.layout.length
  have perm := r.contents
  obtain ⟨c', same, bill⟩ := open_ok (fit.perm perm.symm)
    (Nat.le_trans (Nat.le_of_eq perm.length_eq) size)
  refine ⟨c', same.perm perm, ?_⟩
  have small := (rates d).2.2.2
  have wide := Nat.mul_le_mul_right xs.length (rates d).1
  rw [Nat.add_mul, Nat.one_mul] at wide
  rw [perm.length_eq] at bill
  simp only [rebase, perm.length_eq, Nat.mul_succ]
  omega

theorem Represents.stage_ok {w : Params} {e : Edit}
    (r : Represents w.w age s xs c) (v : Valid w.n xs) (b : Bounded w xs)
    (a : Allowed w xs e) (young : age < w.n) :
    ∃ c', Represents w.w (age+1) (stage w.w s e).frames (applyEdit xs e) c' ∧
      1 + (stage w.w s e).work + c' ≤ c + budget w.w := by
  obtain ⟨p, cp, ch, perm, credits⟩ := r.sound
  have len := r.layout.length
  have weightCap := r.room
  have after := word_of_valid (valid_edit v a.1) (bounded_edit b a)
  have fit := word_of_valid v b
  cases e with
  | put i =>
    have pm : ([i] ++ p).Perm (applyEdit xs (.put i)) := .cons i perm
    have room : 2^0 + weight s < 2^(w.w + 2) := by
      have := w.fits
      rw [Nat.pow_zero, show w.w + 2 = w.w+1+1 by omega, Nat.pow_succ 2 (w.w+1),
        Nat.pow_succ 2 w.w]
      rw [Nat.pow_succ] at weightCap
      omega
    obtain ⟨layout, wt, q, cq, good, pm', bill⟩ :=
      carry_ok ch r.layout (after.perm pm.symm) (by simp) room
    have right : weight (carry w.w 0 [i] s).frames ≤ 2^(w.w+1) + (age+1) := by
      rw [wt, Nat.pow_zero]
      omega
    refine ⟨_, ⟨layout, right, q, cq, good, pm'.trans pm, rfl⟩, ?_⟩
    have := (rates w.w).2.1
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] at bill
    simp only [stage]
    omega
  | del k =>
    have m := (perm.symm.map Job.key).subset a.1
    obtain ⟨i, u, cq, got, _, _, good, bill, shr⟩ :=
      pop_ok ch (fit.perm perm.symm).1 m
    obtain ⟨layout, wt, bankLe⟩ := shr.save r.layout
    rw [stage, got]
    refine ⟨cq + bank w.w u.frames, ⟨layout, ?_, _, cq, good, without_perm k perm, rfl⟩, ?_⟩
    · simp only
      omega
    · have := Nat.mul_le_mul_left (factor w.w) (show s.length ≤ w.w+2 by omega)
      have := (rates w.w).2.2.1
      try simp only
      omega

end Interval
