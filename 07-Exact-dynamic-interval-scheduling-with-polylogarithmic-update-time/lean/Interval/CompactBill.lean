module

public import Interval.CompactPlan

@[expose] public section

namespace Interval.Compact
open Retention Fast Score
variable {a b B C x y : Nat} {l r p q : Pool} {f : Fresh} {A D G : List Nat}
  {u v old : Panel} {g : Transition} {m : Mask}

theorem full_bound (reg : Regular (scan p) B)
    (eq : ∀ i, i ≤ B → m i = packed (scan p i)) :
    (cuts m B).length ≤ 2*outputs B p := by
  rw [cuts_agree eq,cuts,List.length_map]
  let d := fun i => packed (scan p i)
  let xs := (List.range B).filter fun i => decide (d i ≠ d (i+1))
  have facts (i : Nat) (m : i ∈ xs) : i < B ∧ d i ≠ d (i+1) :=
    ⟨List.mem_range.mp (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have sep : Separated d xs := by
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro i j m _ h
    exact ⟨i+1,by omega,h,Ne.symm (facts i m).2⟩
  apply full_runs (xs := xs) reg (fun i m => Nat.le_of_lt (facts i m).1) sep
  intro i m
  obtain ⟨h,ne⟩ := facts i m
  have dwn : (scan p (i+1)).count ≤ (scan p i).count := (reg.count (Nat.le_succ i) h).1
  by_cases hi : 2 ≤ (scan p i).count
  · simp [packed,Nat.not_lt.mpr hi]
  · exact False.elim (ne (by simp [d,packed,show (scan p i).count < 2 by omega,
      show (scan p (i+1)).count < 2 by omega]))

theorem sparse_bound (reg : Regular (scan p) B) (h : Closed B p f G u) :
    (cuts u.mark B).length ≤ 4*outputs B p := by
  obtain ⟨good,z,hz,eq⟩ := h
  by_cases yes : Retention.high p
  · have t := sparse_runs reg hz (within _ B) (alternate _ _) (separated _ _)
    rw [starts,List.length_cons] at t
    rw [cuts_agree eq,outputs,ite_eq_left yes]
    omega
  · have none (i : Nat) (le : i ≤ B) : u.mark i = Option.none := by
      have ok := good.mark i le
      cases e : u.mark i with
      | none => rfl
      | some y =>
        rw [e,Good] at ok
        obtain ⟨rfl,hi,_⟩ := ok
        exact False.elim (yes (Nat.le_trans hi (reg.count (Nat.zero_le i) le).1))
    rw [cuts_agree none]
    have z' : cuts (fun _ => Option.none) B = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i h
      exact (mem_cut.mp h).2.2 rfl
    rw [z']; exact Nat.zero_le _

def sources (B : Nat) (old : Panel) (base : Mask) :=
  Sources.mk (cuts old.full B) (cuts old.mark B) (cuts base B)

def three (p q : Pool) (f : Fresh) : Pools
  | .prior => p
  | .base => baseOf f q
  | .current => q

variable {s : Plan} {base : Mask} {load : Nat}

noncomputable def Phi (B : Nat) (p : Pool) (G : List Nat) :=
  tally (tallCut (scan p) (imageOf p G)) 0 B

theorem apply_bill (h : Closed B p f G old) (reg : Regular (scan p) B)
    (cur : Regular (scan q) B) (prev : Regular (scan (baseOf f q)) B)
    (src : ∀ x, x ≤ B → base x = packed (scan (baseOf f q) x))
    (pos : 0 < load) (cap : A.length ≤ load) (yes : Retention.high q)
    (bill : s.breaks.length ≤ 7 + Phi B q A) :
    Apply load (fun v => outputs B (three p q f v))
      ((sources B old base).cost s.breaks) := by
  apply Apply.patch (Sources.cost_model _ _ _ (Nat.le_refl _))
  · change s.breaks.length+1 ≤ 16*min load (outputs B q)
    exact patch_charge cur A yes pos cap (by unfold Phi at bill; omega)
  · have := full_bound reg h.1.full
    have := sparse_bound reg h
    have := full_bound prev src
    simp only [sources,Sources.runs,three]
    omega

theorem deletion_bill {ks ts : List Nat} {before now : Transition}
    (ho : Regular before B) (hl : Regular g B) (hn : Regular now B) :
    tally (deleteCuts before g now ks ts y) 0 B ≤ 7 + tally (added before now ks ts) 0 B := by
  have h₁ := Score.union (Jump before) (fun x => Across before y x ∨ Jump g x ∨
    Jump now x ∨ added before now ks ts x) (Nat.zero_le B)
  have h₂ := Score.union (Across before y) (fun x => Jump g x ∨ Jump now x ∨
    added before now ks ts x) (Nat.zero_le B)
  have h₃ := Score.union (Jump g) (fun x => Jump now x ∨ added before now ks ts x)
    (Nat.zero_le B)
  have h₄ := Score.union (Jump now) (added before now ks ts) (Nat.zero_le B)
  have := hl.jump_le
  have := hn.jump_le
  have := ho.jump_le
  have := ho.across_le y
  try simp only at h₁ h₂ h₃
  unfold deleteCuts
  omega

theorem build_bill (hl : Regular g B) (hn : Regular (scan p) B) :
    tally (freshCuts g (scan p) (imageOf p A)) 0 B ≤ 2 + Phi B p A := by
  have h₁ := Score.union (Jump g) (fun x => Jump (scan p) x ∨
    tallCut (scan p) (imageOf p A) x) (Nat.zero_le B)
  have h₂ := Score.union (Jump (scan p)) (tallCut (scan p) (imageOf p A)) (Nat.zero_le B)
  have := hl.jump_le
  have := hn.jump_le
  try simp only at h₁
  unfold freshCuts Phi
  omega

end Interval.Compact
