module

public import RangeMode.Profiles

@[expose] public section

/-! Adaptive decision trees. The free advice includes the complete
position-to-pair map, the global counts of all named keys, and the
unordered pair of profiles in EACH designated partition separately.
A probe returns the positions of both named keys of any pair. The tree
may depend arbitrarily on the advice and on the query. -/
namespace RangeMode.Probe

abbrev Reply := List Nat × List Nat

inductive Tree where
  | stop (x : Nat)
  | ask (i : Nat) (next : Reply → Tree)

namespace Tree

def output (A : List Nat) : Nat → Tree → Nat
  | _, .stop x => x
  | 0, .ask _ _ => 0
  | t+1, .ask i next => output A t (next (profile id A i))

/-- Baseline transcript with the output pair appended. -/
def touched (A : List Nat) : Nat → Tree → List Nat
  | _, .stop x => [x/2]
  | 0, .ask _ _ => [0]
  | t+1, .ask i next => i :: touched A t (next (profile id A i))

theorem touched_len (A : List Nat) (t : Nat) (T : Tree) :
    (touched A t T).length ≤ t+1 := by
  induction t generalizing T with
  | zero => cases T <;> simp [touched]
  | succ t ih =>
    cases T with
    | stop => simp [touched]
    | ask i next =>
      rw [touched,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem output_touched {z : Layout} {h : Nat} (t : Nat) (T : Tree)
    (hit : output (z.data h) t T = odd h) : h ∈ touched z.base t T := by
  induction t generalizing T with
  | zero =>
    cases T with
    | stop x => simp only [output,odd] at hit; simp [touched,hit]; omega
    | ask => simp [output,odd] at hit
  | succ t ih =>
    cases T with
    | stop x => simp only [output,odd] at hit; simp [touched,hit]; omega
    | ask i next =>
      rw [output] at hit
      rw [touched,List.mem_cons]
      by_cases he : i = h
      · exact Or.inl he.symm
      · rw [Layout.other_unchanged he id z]
        exact Or.inr (ih _ hit)

end Tree

def cuts (P : Partition) (a m : Nat) :=
  (List.range m).any (fun h => P (a+h) != P (a+m+h))

theorem cuts_spec {P : Partition} {a m : Nat} :
    cuts P a m = true ↔ ∃ h < m, P (a+h) ≠ P (a+m+h) := by
  simp [cuts]

def detects (P : Partition) (z : Layout) : Bool :=
  cuts P z.a z.m && cuts P (z.half+z.b) z.m

theorem incomplete {z : Layout} (hz : z.Valid) {P : Partition} (hd : detects P z = false)
    {h : Nat} (hh : h < z.m) : Same P z.base (z.data h) := by
  intro j
  by_cases e : j = h
  · subst j
    obtain ⟨hn,hr⟩ := Layout.profile_at hz hh P
    rw [hn,hr]
    by_cases hl : P (z.a+h) = P (z.a+z.m+h)
    · right; simp [hl]
    · have hcl : cuts P z.a z.m = true := cuts_spec.mpr ⟨h,hh,hl⟩
      have hcr : P (z.half+z.b+h) = P (z.half+z.b+z.m+h) := by
        apply Decidable.byContradiction
        intro hv
        have ht : cuts P (z.half+z.b) z.m = true := cuts_spec.mpr ⟨h,hh,hv⟩
        simp [detects,hcl,ht] at hd
      left; simp [hcr]
  · exact Or.inl (Layout.other_unchanged e P z)

def identical (A B : List Nat) := ∀ i, profile (fun _ => 0) A i = profile (fun _ => 0) B i

theorem counts_same {z : Layout} (hz : z.Valid) {h : Nat} (hh : h < z.m) :
    identical z.base (z.data h) := by
  intro i
  by_cases e : i = h
  · subst i
    obtain ⟨hn,hr⟩ := Layout.profile_at hz hh (fun _ => 0)
    rw [hn,hr]
  · exact Layout.other_unchanged e _ _

structure Scheme where
  family : List Partition
  plan : List Nat → Nat → Nat → Tree
  stable : ∀ A B l r, Skeleton A = Skeleton B → identical A B →
      (∀ P ∈ family, Same P A B) → plan A l r = plan B l r

namespace Scheme
def answer (D : Scheme) (t : Nat) (A : List Nat) (l r : Nat) :=
  Tree.output A t (D.plan A l r)

def hits (D : Scheme) (t : Nat) (z : Layout) (h : Nat) :=
  decide (D.answer t (z.data h) z.start z.stop = odd h)

theorem exact_hit {D : Scheme} {z : Layout} {h t : Nat} (hz : z.Valid) (hh : h < z.m)
    (ok : Exact (z.data h) z.start z.stop (D.answer t (z.data h) z.start z.stop)) :
    D.hits t z h = true := decide_eq_true (Layout.unique hz hh ok.2.2)

theorem hit_touched {D : Scheme} {z : Layout} {h t : Nat} (hz : z.Valid) (hh : h < z.m)
    (miss : ∀ P ∈ D.family, detects P z = false) (hit : D.hits t z h = true) :
    h ∈ Tree.touched z.base t (D.plan z.base z.start z.stop) := by
  have hs := D.stable z.base (z.data h) z.start z.stop (z.skeleton_same h)
    (counts_same hz hh) (fun P hp => incomplete hz (miss P hp) hh)
  have he := of_decide_eq_true hit
  unfold answer at he
  rw [← hs] at he
  exact Tree.output_touched t _ he

end Scheme
end RangeMode.Probe
