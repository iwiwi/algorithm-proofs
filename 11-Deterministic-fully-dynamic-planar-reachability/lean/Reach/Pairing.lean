module
public import Reach.Choose

@[expose] public section

/-! Incidence transpose identity. For a balanced edge vector no coloring
can select exactly one edge of its support. This is used both before and
after arbitrary deletions without changing the embedding of the snapshot. -/
namespace Reach.Flux

variable {X E : Type}

def inner : List X → Signal X → Signal X → Bool
  | [],_,_ => false
  | x::xs,a,b => a x && b x ^^ inner xs a b

theorem inner_zero (L : List X) (a : Signal X) : inner L zero a = false := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [zero,inner,ih]

theorem distribution (L : List X) (a b c : Signal X) :
    inner L (plus a b) c = (inner L a c ^^ inner L b c) := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    simp only [inner,ih,plus,Bool.and_xor_distrib_right,Bool.xor_assoc]
    rw [Bool.xor_left_comm (b x && c x)]

theorem orthogonal {L : List X} {a b : Signal X} (dis : ∀ x, x ∈ L → a x = true → b x = false) :
    inner L a b = false := by
  induction L with
  | nil => rfl
  | cons x l ih =>
    have rest := ih (fun y m => dis _ (.tail _ m))
    by_cases k : a x = true
    · simp [inner,dis _ (.head _) k,rest]
    · simp [inner,k,rest]

theorem single_charge {L : List X} {a b : Signal X} {e : X} (nd : L.Nodup) (m : e ∈ L)
    (u : a e = true) (v : b e = true)
    (only : ∀ x, x ∈ L → a x = true → b x = true → x = e) :
    inner L a b = true := by
  induction L with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨miss,distinct⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | m
    · have rest : inner l a b = false :=
        orthogonal (fun y h yes => by
          have no : ¬ b y = true := fun k => miss (only _ (.tail _ h) yes k ▸ h)
          simpa using no)
      simp [inner,u,v,rest]
    · have rest := ih distinct m (fun y k => only y (.tail _ k))
      have none : ¬ (a x = true ∧ b x = true) :=
        fun ⟨h,k⟩ => miss ((only _ (.head _) h k).symm ▸ m)
      rw [inner,rest]
      cases p : a x <;> cases q : b x <;> simp_all

variable [DecidableEq X]

theorem unit_inner {U : List X} {x : X} (u : Universe U) (s : Signal X) :
    inner U (unit x) s = s x := by
  by_cases k : s x = true
  · rw [k]
    exact single_charge u.unique (u.all x) (by simp [unit]) k (fun _ _ h _ => by simpa [unit] using h)
  · have off := orthogonal (L := U) (a := unit x) (b := s) (by
      intro y m t
      have eq : y = x := by simpa [unit] using t
      subst y; simpa using k)
    rw [off]
    simpa using Ne.symm (show s x ≠ true from k)

theorem incidence {U : List X} (u : Universe U)
    (p : Ends X E) (L : List E) (s : Signal E) (c : Signal X) :
    inner U (balance p L s) c = inner L s (delta p c) := by
  induction L with
  | nil => simp [balance,inner_zero,inner]
  | cons e l ih =>
    rw [balance,distribution,ih,inner]
    cases k : s e
    · simp [bit_false,inner_zero]
    · simp only [bit_true,column,distribution,unit_inner u,delta,Bool.true_and]

theorem cannot_isolate {U : List X} (u : Universe U)
    {p : Ends X E} {L : List E} {s : Signal E} {c : Signal X}
    (nd : L.Nodup) (flat : balance p L s = zero)
    {e : E} (m : e ∈ L) (on : s e = true)
    (except : ∀ a, a ∈ L → s a = true → a ≠ e → delta p c a = false) :
    delta p c e = false := by
  by_cases yes : delta p c e = true
  · have val : inner L s (delta p c) = true := by
      apply single_charge nd m on yes
      intro x h t k
      by_cases eq : x = e
      · exact eq
      · rw [except x h t eq] at k
        contradiction
    rw [← incidence u,flat,inner_zero] at val
    contradiction
  · simpa using yes

end Reach.Flux
