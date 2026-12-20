module

-- Adapted from SortForge by Anton Totomanov.
-- MIT, copyright 2026 totomanov. See THIRD_PARTY.md for revision and notice.

public import Lift.SubtreeBudgetTree
public import Lift.SubQuadraticSort

@[expose] public section

namespace SubtreeBudgetNet

open SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree SubQuadraticSort

theorem applyCEs_append (g1 g2 : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs (g1 ++ g2) v = applyCEs g2 (applyCEs g1 v) := by
  induction g1 generalizing v with
  | nil => rfl
  | cons g gs ih => rcases g with ⟨a, b⟩; exact ih (applyCE a b v)

theorem applyCEs_frame (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat)
    (h : ∀ g ∈ net, g.1 ≠ w ∧ g.2 ≠ w) : applyCEs net v w = v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨a, b⟩
    have hg := h (a, b) (List.Mem.head _)
    have hrest := ih (applyCE a b v) (fun g' hg' => h g' (List.Mem.tail _ hg'))
    rw [applyCEs, hrest]; unfold applyCE
    have h1 : w ≠ a := hg.1.symm
    have h2 : w ≠ b := hg.2.symm
    simp [h1, h2]

def pairGates {h : Nat} (W' : Fin (2 * h) → Nat) : List (Nat × Nat) :=
  (List.finRange h).map fun i =>
    let u := W' ⟨2 * i.val, by omega⟩
    let v := W' ⟨2 * i.val + 1, by omega⟩
    (min u v, max u v)

def leftWires {h : Nat} (W' : Fin (2 * h) → Nat) : Fin h → Nat :=
  fun i => min (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩)

def rightWires {h : Nat} (W' : Fin (2 * h) → Nat) : Fin h → Nat :=
  fun i => max (W' ⟨2 * i.val, by omega⟩) (W' ⟨2 * i.val + 1, by omega⟩)

theorem pairGates_length {h : Nat} (W' : Fin (2 * h) → Nat) : (pairGates W').length = h := by
  unfold pairGates; simp [List.length_finRange]

theorem leftWires_inj {h : Nat} {W' : Fin (2 * h) → Nat} (hinj : ∀ i j, W' i = W' j → i = j) :
    ∀ i j : Fin h, leftWires W' i = leftWires W' j → i = j := fun i j heq => by
  unfold leftWires at heq; change (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _) at heq
  split at heq <;> split at heq <;> (have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; exact Fin.ext (by omega))

theorem rightWires_inj {h : Nat} {W' : Fin (2 * h) → Nat} (hinj : ∀ i j, W' i = W' j → i = j) :
    ∀ i j : Fin h, rightWires W' i = rightWires W' j → i = j := fun i j heq => by
  unfold rightWires at heq; change (if _ ≤ _ then _ else _) = (if _ ≤ _ then _ else _) at heq
  split at heq <;> split at heq <;> (have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; exact Fin.ext (by omega))

theorem leftWires_disjoint_rightWires {h : Nat} {W' : Fin (2 * h) → Nat}
    (hinj : ∀ i j, W' i = W' j → i = j) (i j : Fin h) : leftWires W' i ≠ rightWires W' j := by
  intro heq
  unfold leftWires rightWires at heq
  have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
  have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  rw [hmin, hmax] at heq
  split at heq <;> split at heq
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h
    have hij : i = j := Fin.ext (by omega); subst hij; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h
    have hij : i = j := Fin.ext (by omega); subst hij; omega
  · have h := congrArg Fin.val (hinj _ _ heq); dsimp at h; omega

theorem applyCEs_pairGates {h : Nat} {W' : Fin (2 * h) → Nat}
    (hinj : ∀ i j, W' i = W' j → i = j) (val : Nat → Bool) (i : Fin h) :
    applyCEs (pairGates W') val (leftWires W' i) =
      (val (W' ⟨2 * i.val, by omega⟩) && val (W' ⟨2 * i.val + 1, by omega⟩)) ∧
    applyCEs (pairGates W') val (rightWires W' i) =
      (val (W' ⟨2 * i.val, by omega⟩) || val (W' ⟨2 * i.val + 1, by omega⟩)) := by
  have hsplit : ∀ (l : List (Fin h)) (v : Nat → Bool),
      i ∈ l → l.Nodup →
      applyCEs (l.map fun j => (leftWires W' j, rightWires W' j)) v (leftWires W' i) =
        (v (W' ⟨2 * i.val, by omega⟩) && v (W' ⟨2 * i.val + 1, by omega⟩)) ∧
      applyCEs (l.map fun j => (leftWires W' j, rightWires W' j)) v (rightWires W' i) =
        (v (W' ⟨2 * i.val, by omega⟩) || v (W' ⟨2 * i.val + 1, by omega⟩)) := by
    intro l; induction l with
    | nil => intro _ hmem; cases hmem
    | cons j js ih =>
      intro v hmem hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, applyCEs]
      by_cases hij : j = i
      · subst hij
        have hdisj_l : ∀ g ∈ js.map (fun k => (leftWires W' k, rightWires W' k)),
            g.1 ≠ leftWires W' j ∧ g.2 ≠ leftWires W' j := by
          intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨k, hk, rfl⟩
          exact ⟨fun h => hnd.1 (by rwa [leftWires_inj hinj k j h] at hk),
                 (leftWires_disjoint_rightWires hinj j k).symm⟩
        have hdisj_r : ∀ g ∈ js.map (fun k => (leftWires W' k, rightWires W' k)),
            g.1 ≠ rightWires W' j ∧ g.2 ≠ rightWires W' j := by
          intro g hg; rw [List.mem_map] at hg; rcases hg with ⟨k, hk, rfl⟩
          exact ⟨leftWires_disjoint_rightWires hinj k j,
                 fun h => hnd.1 (by rwa [rightWires_inj hinj k j h] at hk)⟩
        rw [applyCEs_frame _ _ _ hdisj_l, applyCEs_frame _ _ _ hdisj_r]
        unfold applyCE
        have hne : rightWires W' j ≠ leftWires W' j := (leftWires_disjoint_rightWires hinj j j).symm
        simp only [↓reduceIte, hne]
        unfold leftWires rightWires
        have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
        have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
        rw [hmin, hmax]; split
        · exact ⟨rfl, rfl⟩
        · exact ⟨Bool.and_comm _ _, Bool.or_comm _ _⟩
      · have hmem_js : i ∈ js := by cases hmem with | head => exact absurd rfl hij | tail _ h => exact h
        have ⟨hl, hr⟩ := ih (applyCE (leftWires W' j) (rightWires W' j) v) hmem_js hnd.2
        have hne_pair : ∀ (k : Fin (2 * h)), k.val / 2 ≠ j.val →
            W' k ≠ leftWires W' j ∧ W' k ≠ rightWires W' j := fun k hk => by
          have hmin : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
          have hmax : ∀ a b : Nat, max a b = if a ≤ b then b else a := fun _ _ => rfl
          refine ⟨fun heq => ?_, fun heq => ?_⟩
          · unfold leftWires at heq; rw [hmin] at heq
            split at heq <;> (have := congrArg Fin.val (hinj _ _ heq); dsimp at this; omega)
          · unfold rightWires at heq; rw [hmax] at heq
            split at heq <;> (have := congrArg Fin.val (hinj _ _ heq); dsimp at this; omega)
        have hne_i : i.val ≠ j.val := fun h => hij (Fin.ext h.symm)
        have ⟨hne_u1, hne_u2⟩ := hne_pair ⟨2 * i.val, by omega⟩ (by dsimp; omega)
        have ⟨hne_v1, hne_v2⟩ := hne_pair ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega)
        have hu : applyCE (leftWires W' j) (rightWires W' j) v (W' ⟨2 * i.val, by omega⟩) = v (W' ⟨2 * i.val, by omega⟩) := by
          unfold applyCE; simp [hne_u1, hne_u2]
        have hv : applyCE (leftWires W' j) (rightWires W' j) v (W' ⟨2 * i.val + 1, by omega⟩) = v (W' ⟨2 * i.val + 1, by omega⟩) := by
          unfold applyCE; simp [hne_v1, hne_v2]
        rw [hu, hv] at hl hr; exact ⟨hl, hr⟩
  exact hsplit (List.finRange h) val (List.mem_finRange i) (List.nodup_finRange h)

end SubtreeBudgetNet
