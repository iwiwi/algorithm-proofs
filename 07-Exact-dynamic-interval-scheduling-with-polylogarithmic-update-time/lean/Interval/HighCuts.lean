module

public import Interval.Saturate

@[expose] public section

namespace Interval.Retention
open Score

variable {B : Nat} {p : Pool} {A : List Nat} {f : Fresh} {mask : Nat → Option Out}

def pairs (h : Nat) (ts : List Nat) : List Out :=
  ts.map (fun y => ⟨h,y⟩) ++ ts.map (fun y => ⟨h-1,y⟩)

theorem distinct_outputs {xs ts : List Nat} (reg : Regular (scan p) B)
    (within : ∀ x ∈ xs, x ≤ B)
    (hit : ∀ x ∈ xs, (scan p x).last ∈ ts) (nd : (xs.map (scan p)).Nodup) :
    xs.length ≤ 2*ts.length := by
  have sub : xs.map (scan p) ⊆ pairs (scan p 0).count ts := by
    intro o m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    have c := reg.count (Nat.zero_le _) (within x mx)
    rw [pairs, List.mem_append]
    by_cases same : (scan p x).count = (scan p 0).count
    · left
      exact List.mem_map.mpr ⟨_, hit x mx, Out.ext same.symm rfl⟩
    · right
      exact List.mem_map.mpr ⟨_, hit x mx, Out.ext (by dsimp; omega) rfl⟩
  have := distinct_le nd sub
  simp only [pairs, List.length_append, List.length_map] at this
  omega

/-- Any sequence of samples from distinct, ordered, nonblank runs of
the saturated sparse map obeys the two simultaneous size bounds. -/
theorem marked_runs {xs : List Nat} (reg : Regular (scan p) B)
    (ok : ValidMask B p f A mask)
    (within : ∀ x ∈ xs, x ≤ B)
    (hit : ∀ x ∈ xs, saturate B p mask x ≠ none)
    (sep : xs.Pairwise fun x y =>
      ∃ z, x ≤ z ∧ z ≤ y ∧ saturate B p mask z ≠ saturate B p mask x) :
    xs.length ≤ 2*min A.length (terminals p B).length := by
  have nd : (xs.map (scan p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sep
    intro x y _ my separated eq
    obtain ⟨z, xz, zy, diff⟩ := separated
    exact diff (saturated (fiber_interval reg (Nat.le_trans xz zy) (within y my) eq xz zy))
  have final : ∀ x ∈ xs, (scan p x).last ∈ terminals p B :=
    fun x m => terminal_iff.mpr ⟨x, within x m, rfl⟩
  have anchored : ∀ x ∈ xs, (scan p x).last ∈ imageOf p A := by
    intro x m
    have valid := saturate_good ok x (within x m)
    cases g : saturate B p mask x with
    | none => exact False.elim (hit x m g)
    | some z =>
      rw [g, Good] at valid
      obtain ⟨rfl, _, mem⟩ := valid
      exact mem
  have h1 := distinct_outputs reg within final nd
  have h2 := distinct_outputs reg within anchored nd
  rw [imageOf, List.length_map] at h2
  omega

def tallCut (g : Transition) (ks : List Nat) (x : Nat) :=
  2 ≤ (g x).count ∧ Cut g ks x

def added (g h : Transition) (ks ts : List Nat) (x : Nat) :=
  tallCut h ts x ∧ ¬tallCut g ks x

theorem potential_bound (reg : Regular (scan p) B) (A : List Nat) :
    tally (tallCut (scan p) (imageOf p A)) 0 B ≤ 4*min A.length (terminals p B).length := by
  have h : tally (tallCut (scan p) (imageOf p A)) 0 B ≤ 4*(imageOf p A).length :=
    Nat.le_trans (Score.mono (Nat.zero_le _) (fun _ _ _ h => h.2)) (reg.cuts_le _)
  rw [show (imageOf p A).length = A.length by simp [imageOf]] at h
  have other : tally (tallCut (scan p) (imageOf p A)) 0 B ≤
      4*(terminals p B).length := by
    apply Nat.le_trans _ (reg.cuts_le _)
    apply Score.mono (Nat.zero_le _)
    rintro x _ xb ⟨_, k, _, eq, lt, _, _⟩
    exact ⟨(scan p x).last, terminal_iff.mpr ⟨x, by omega, rfl⟩, eq, lt,
      Nat.le_refl _, Nat.le_of_lt lt⟩
  omega

theorem potential_low (reg : Regular (scan p) B) (low : ¬high p) (A : List Nat) :
    tally (tallCut (scan p) A) 0 B = 0 := by
  apply Score.empty (Nat.zero_le _)
  intro x _ xb h
  exact low (Nat.le_trans h.1 (reg.count (Nat.zero_le x) (Nat.le_of_lt xb)).1)

theorem tall_gain {g h : Transition} (reg : Regular g B) {ks ts : List Nat}
    (persist : ks ⊆ ts) {y : Nat} (stable : ∀ x, x ≤ B → (g x).last ≠ y → g x = h x) :
    tally (added g h ks ts) 0 B + tally (tallCut g ks) 0 B ≤
    tally (tallCut h ts) 0 B + 4 := by
  let loss := fun x => tallCut g ks x ∧ ¬tallCut h ts x
  have lost : tally loss 0 B ≤ tally (Across g y) 0 B := by
    apply Score.mono (Nat.zero_le _)
    rintro x _ xb ⟨⟨hi, k, m, ac⟩, gone⟩
    by_cases l : (g x).last = y
    · exact ⟨ac.1, ac.2.1, by omega, by have := ac.2.1; omega⟩
    by_cases r : (g (x+1)).last = y
    · exact ⟨ac.1, ac.2.1, by have := ac.2.1; omega, by omega⟩
    apply False.elim
    apply gone
    have eq := stable x (by omega) l
    refine ⟨by rw [← eq]; exact hi, k, persist m, ?_⟩
    unfold Across
    rw [← eq, ← stable (x+1) xb r]
    exact ac
  have same := Score.gain (p := tallCut g ks) (q := tallCut h ts) (Nat.zero_le B)
  change tally (added g h ks ts) 0 B + _ = tally loss 0 B + _ at same
  have := reg.across_le y
  omega

theorem vanishing {l r : Pool} {j : Job} (ord : Sorted (l++r)) (low : ¬high (l++r))
    (B : Nat) (A : List Nat) :
    tally (tallCut (scan (l++j::r)) A) 0 B = 0 := by
  have old (x : Nat) (h : 2 ≤ (scan (l++j::r) x).count) :
      (scan (l++j::r) x).last = (scan r j.r).last := by
    rcases scan_delete l j r x with changed | fixed
    · exact changed.2
    have fit := chosen_feasible (l++r) x
    have cap := scan_upper ord 0 (xs := chosen (l++r) x)
      ⟨fit.1, fit.2.weaken (Nat.zero_le _)⟩
    rw [chosen_length] at cap
    rw [fixed.1] at h
    exact False.elim (low (Nat.le_trans h cap))
  apply Score.empty (Nat.zero_le _)
  rintro x _ _ ⟨h, k, _, eq, lt, _, _⟩
  rw [old x h, old (x+1) (by omega)] at lt
  omega

end Interval.Retention
