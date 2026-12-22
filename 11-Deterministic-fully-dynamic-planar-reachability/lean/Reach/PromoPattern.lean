module
public import Reach.RailBankRun

@[expose] public section

/-! In the subsequence reached by a common pivot, entries differing from the first bit form a linear interval. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

abbrev Pattern := Bool × Nat × Nat

def initial (P : Nat → Bool) (L : List Nat) := P (L.headD 0)
def others (P : Nat → Bool) (L : List Nat) := L.filter (fun i => P i ^^ initial P L)
def pattern (P : Nat → Bool) (L : List Nat) : Pattern :=
  (initial P L,(others P L).headD 1,(others P L).reverse.headD 0)
def reads (r : Pattern) (i : Nat) :=
  (r.1 = false ∧ r.2.1 ≤ i ∧ i ≤ r.2.2) ∨
  (r.1 = true ∧ (i < r.2.1 ∨ r.2.2 < i))

theorem hd_bound {R : Nat → Nat → Prop} (h : L.Pairwise R) (t : i ∈ L) (d : Nat) :
    L.headD d = i ∨ R (L.headD d) i := by
  cases L with
  | nil => contradiction
  | cons a l =>
    rcases List.mem_cons.mp t with rfl|m
    · exact .inl rfl
    exact .inr ((List.pairwise_cons.mp h).1 _ m)

theorem endpoints (h : L.Pairwise (· < ·)) (t : i ∈ L) :
    L.headD 1 ≤ i ∧ i ≤ L.reverse.headD 0 := by
  have v : L.reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr h
  have := hd_bound h t 1
  have := hd_bound v (List.mem_reverse.mpr t) 0
  omega

def Convex (P : Nat → Bool) (L : List Nat) :=
  ∀ a ∈ others P L, ∀ b ∈ L, ∀ d ∈ others P L, a < b → b < d → b ∈ others P L

theorem bounds (h : L.Pairwise (· < ·)) (v : Convex P L) (t : i ∈ L) :
    (others P L).headD 1 ≤ i ∧ i ≤ (others P L).reverse.headD 0 ↔ i ∈ others P L := by
  refine ⟨?_,fun q => endpoints (h.filter _) q⟩
  rintro ⟨l,r⟩
  by_cases e : ∃ z, z ∈ others P L
  · obtain ⟨z,m⟩ := e
    have b := headD_member m 1
    have c := List.mem_reverse.mp (headD_member (List.mem_reverse.mpr m) 0)
    rcases Nat.eq_or_lt_of_le l with f|f
    · exact f ▸ b
    rcases Nat.eq_or_lt_of_le r with g|g
    · exact g.symm ▸ c
    exact v _ b i t _ c f g
  have z := List.eq_nil_iff_forall_not_mem.mpr (fun j q => e ⟨j,q⟩)
  simp [z] at l r; omega

theorem others_iff : i ∈ others P L ↔ i ∈ L ∧ P i ≠ initial P L := by
  rw [others,List.mem_filter]
  cases P i <;> cases initial P L <;> simp

theorem exact_pattern (h : L.Pairwise (· < ·)) (v : Convex P L) (t : i ∈ L) :
    reads (pattern P L) i ↔ P i = true := by
  have q := (bounds h v t).trans others_iff
  simp only [reads,pattern]
  cases e : initial P L <;> cases d : P i <;> simp [t,e,d] at q ⊢ <;> omega

end Reach.Promote
