module

public import Shellsort.Model

/-! A three-key sanity check of both universal quantifiers by kernel reduction. -/

@[expose] public section
namespace Shellsort.Demo

/-- All orderings obtained by removing one element at a time. -/
def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, ys => ys.flatMap fun x => (orders k (ys.erase x)).map (x :: ·)

theorem covers {xs ys : List Nat} (hp : xs.Perm ys) :
    xs ∈ orders xs.length ys := by
  induction xs generalizing ys with
  | nil => simp [orders]
  | cons x xs ih =>
    have hy : x ∈ ys := hp.mem_iff.mp (by simp)
    have htail : xs.Perm (ys.erase x) := (hp.trans (List.perm_cons_erase hy)).cons_inv
    simp only [List.length_cons, orders, List.mem_flatMap, List.mem_map]
    exact ⟨x, hy, xs, ih htail, rfl⟩

theorem allThree {xs : List Nat} (hp : Input 3 xs) :
    cost xs [1] ≤ 3 := by
  have h := covers hp
  have len : xs.length = 3 := hp.length_eq.trans List.length_range
  rw [len] at h
  have q : (orders 3 (List.range 3)).all (fun z => decide (cost z [1] ≤ 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp q xs h)

theorem tables {hs} (h : Reduced 3 hs) : hs = [1] ∨ hs = [2,1] := by
  match hs with
  | [] => contradiction
  | [x] => exact .inl (by rw [h.1])
  | [x,y] =>
    simp only [Reduced] at h
    have hx : x = 2 := by omega
    exact .inr (by rw [hx, h.2.2.1])
  | _ :: _ :: _ :: _ => simp only [Reduced] at h; omega

/-- For three keys the optimum is three, with unique minimizer [1]. -/
theorem optimalThree :
    Reduced 3 [1] ∧
    ∀ hs, Reduced 3 hs →
      (∃ xs, Input 3 xs ∧ 3 ≤ cost xs hs) ∧
      ((∀ xs, Input 3 xs → cost xs hs ≤ 3) ↔ hs = [1]) := by
  refine ⟨by simp [Reduced], ?_⟩
  intro hs h
  have h1 : Input 3 [2,1,0] := by unfold Input; decide +kernel
  have h2 : Input 3 [0,2,1] := by unfold Input; decide +kernel
  rcases tables h with rfl | rfl
  · exact ⟨⟨_,h1,by decide +kernel⟩, fun _ => rfl, fun _ _ hx => allThree hx⟩
  · refine ⟨⟨_,h2,by decide +kernel⟩, ?_, fun he => by contradiction⟩
    intro hx
    have bound := hx _ h2
    have strict : 3 < cost [0,2,1] [2,1] := by decide +kernel
    exact False.elim (Nat.not_le.mpr strict bound)

end Shellsort.Demo

