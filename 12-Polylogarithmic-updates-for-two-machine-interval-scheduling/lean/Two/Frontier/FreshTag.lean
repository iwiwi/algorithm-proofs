module
public import Two.Frontier.Signals

@[expose] public section
namespace Two
open Duo Keys

def marksFor (P : Int) (f u : Int → Int) (p : Signal) : Marks :=
  ⟨pulse P f p, pulse P f p, pulse P u p⟩

variable {P : Int} {s : List Job} {a : Duo} {u : Int → Int} {l : Marks}

theorem initial_tags (hp : 0 < P) (v : Valid s) (p : Signal) :
    Tags P (ofJobs P s) (intended P s p)
      (marksFor P (first P s) (intended P s p) p) := by
  cases p with
  | none =>
    refine ⟨fun _ => Int.le_refl _, fun x h => False.elim ((Int.lt_irrefl _) h),
      fun x h => False.elim ((Int.not_lt.mpr (capped_ge hp v x)) h),
      fun x h _ => False.elim ((Int.lt_irrefl _) h)⟩
  | some p =>
    have z (x : Int) : second P s p x ≤ diag P s x := by
      by_cases e : first P s p%P = first P s x%P
      · rw [periodic_meet hp v e]
        exact (diag_lift hp v).mono (Int.min_le_right ..)
      · rw [separate hp v e]
        exact first_le hp v x x
    have h (x : Int) (lt : first P s x < second P s p x) :
        first P s x%P = first P s p%P :=
      Eq.symm (Decidable.byContradiction fun e => Int.ne_of_lt lt (separate hp v e).symm)
    constructor
    · exact first_le hp v p
    · intro x lt
      exact (mem_one ..).mpr (h x lt)
    · intro x lt
      have same := h x (Int.lt_of_le_of_lt (capped_ge hp v x) lt)
      change capped P s x < second P s p x at lt
      have := z x
      have e : capped P s x = first P s x+P := by unfold capped at *; omega
      exact (mem_one ..).mpr (by
        change capped P s x%P = first P s p%P
        rw [e,Int.add_emod_right,same])
    · intro x lo hi
      have same := h x lo
      apply (mem_one ..).mpr
      change second P s p x%P = second P s p p%P
      have l : second P s p x < diag P s x :=
        Int.lt_of_lt_of_le hi (Int.min_le_right ..)
      have k := periodic_meet hp v same.symm
      have t : p + (first P s x-first P s p) ≤ x := by
        by_cases q : x ≤ p + (first P s x-first P s p)
        · rw [Int.min_eq_right q] at k; omega
        omega
      rw [k,Int.min_eq_left t,diag_shift hp v _ _ (div_diff.mpr same)]
      exact shift_mod _ (div_diff.mpr same)

def afterClamp (P : Int) (p : Signal) (u : Int → Int) (l : Marks) : Marks :=
  ⟨l.fronts,l.high,l.middle.union (pulse P u p)⟩

theorem tags_clamp (hp : 0 < P) (c : a.Ok P) (d : Circle P u) (p : Signal)
    (z : Tags P a u l) :
    Tags P a (fun x => u (clamp P a.f p x)) (afterClamp P p u l) := by
  constructor
  · intro x
    have h := z.above (clamp P a.f p x)
    rwa [clamp_keep hp c.base] at h
  · intro x e
    exact z.low _ (Int.lt_of_lt_of_le e (d.mono ((clamp_lift hp c.base p).down x)))
  · intro x e
    exact z.high _ (Int.lt_of_lt_of_le e (d.mono ((clamp_lift hp c.base p).down x)))
  · intro x lo hi
    apply (mem_union ..).mpr
    cases p with
    | none => exact .inl (z.mid _ lo hi)
    | some p =>
      rcases gate_or P p (tip P a.f p) x with e|e
      · change clamp P a.f (some p) x = x at e
        rw [e] at lo hi ⊢
        exact .inl (z.mid _ lo hi)
      · exact .inr ((mem_one ..).mpr (d.congr e))

end Two
