module

public import Two.Listing.Select
public import Two.Listing.Size

@[expose] public section

namespace Two.Output

open Label

namespace Acc

/-- A positive test implies that at least one job will be selected.
It suffices that some job was available on entry. An earlier acceptance
can make that job unavailable but is itself enough for the charge. -/
def awake (a : Acc) (l : List Ticket) :=
  peak l ≠ 0 ∧ (a.x ≤ peak l ∨ a.y ≤ peak l)

instance (a : Acc) (l : List Ticket) : Decidable (a.awake l) := by
  unfold awake; infer_instance

theorem gain (a : Acc) (l : List Ticket) : a.out.length ≤ (a.feed l).out.length := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    rw [cons]
    apply Nat.le_trans _ (ih _)
    split
    · unfold offer
      split
      · exact Nat.le_succ _
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem outcome (a : Acc) (l : List Ticket) :
    (a.awake l ∧ a.out.length < (a.feed l).out.length) ∨
    (¬a.awake l ∧ a.feed l = a) := by
  induction l with
  | nil => exact .inr ⟨by simp [awake,peak],rfl⟩
  | cons e l ih =>
    rw [cons,awake,peak]
    unfold awake at ih
    split
    · by_cases y : a.y ≤ e.job.l+1
      · refine .inl ⟨by omega, Nat.lt_of_lt_of_le ?_ (gain _ _)⟩
        rw [offer,ite_eq_left y]; exact Nat.lt_succ_self _
      by_cases x : a.x ≤ e.job.l+1
      · refine .inl ⟨by omega, Nat.lt_of_lt_of_le ?_ (gain _ _)⟩
        rw [offer,ite_eq_right y,ite_eq_left x]; exact Nat.lt_succ_self _
      rw [offer,ite_eq_right y,ite_eq_right x]
      rcases ih with ⟨h,u⟩|⟨h,u⟩
      · exact .inl ⟨by omega,u⟩
      · exact .inr ⟨by omega,u⟩
    · exact ih

theorem skip {a : Acc} {l : List Ticket} (h : ¬ a.awake l) : a.feed l = a :=
  ((outcome a l).resolve_left fun b => h b.1).2

theorem hit {a : Acc} {l : List Ticket} (h : a.awake l) :
    a.out.length < (a.feed l).out.length :=
  ((outcome a l).resolve_right fun b => b.1 h).2

end Acc

/-- The empty sequence is the only degenerate page. -/
def Safe (r : Rope) := r.Dense ∨ r=Rope.page []

theorem safe {s : Shelf} (h : s.Good) : Safe s.packed := by
  by_cases e : s.count=0
  · exact Or.inr (Shelf.packed_empty e)
  exact Or.inl (h.packed_dense e)

/-- Count all branch nodes above the bottom d generations. -/
def upper (d : Nat) : Rope → Nat
  | .page _ => 0
  | .two l r => (if d≤l.rank then 1 else 0) + upper d l + upper d r
  | .three l m r => (if d≤l.rank then 1 else 0) + upper d l + upper d m + upper d r

theorem measure (d : Nat) {s : Rope} (v : s.Dense) :
    (upper d s+1)*2^(min d s.rank) ≤ s.items.length ∧
      (s.rank≤d → upper d s=0) := by
  unfold Rope.Dense at *
  induction s with
  | page l =>
    rw [Rope.Good] at v
    simpa [upper,Rope.rank,Rope.items] using (show 1 ≤ l.length from v.1)
  | two l r ih jh =>
    rw [Rope.Good] at v
    obtain ⟨a,b⟩ := ih v.2.1
    obtain ⟨c,e⟩ := jh v.2.2
    rw [←v.1] at c e
    rw [upper,Rope.rank,Rope.items,List.length_append]
    by_cases h : d≤l.rank
    · rw [ite_eq_left h,Nat.min_eq_left (by omega)]
      rw [Nat.min_eq_left h,Nat.add_mul] at a c
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
      constructor <;> omega
    rw [ite_eq_right h,b (by omega),e (by omega),Nat.min_eq_right (by omega),Nat.pow_succ]
    rw [Nat.min_eq_right (by omega),b (by omega)] at a
    rw [Nat.min_eq_right (by omega),e (by omega)] at c
    constructor <;> omega
  | three l m r ih jh kh =>
    rw [Rope.Good] at v
    obtain ⟨a,b⟩ := ih v.2.2.1
    obtain ⟨c,e⟩ := jh v.2.2.2.1
    obtain ⟨f,g⟩ := kh v.2.2.2.2
    rw [←v.1] at c e
    rw [←v.2.1] at f g
    rw [upper,Rope.rank,Rope.items,List.length_append,List.length_append]
    by_cases h : d≤l.rank
    · rw [ite_eq_left h,Nat.min_eq_left (by omega)]
      rw [Nat.min_eq_left h,Nat.add_mul] at a c f
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
      constructor <;> omega
    rw [ite_eq_right h,b (by omega),e (by omega),g (by omega),Nat.min_eq_right (by omega),Nat.pow_succ]
    rw [Nat.min_eq_right (by omega),b (by omega)] at a
    rw [Nat.min_eq_right (by omega),e (by omega)] at c
    constructor <;> omega

theorem upper_le (d : Nat) {s : Rope} (v : Safe s) :
    upper d s * 2^d ≤ s.items.length := by
  rcases v with g|rfl
  · obtain ⟨h,u⟩ := measure d g
    by_cases z : s.rank ≤ d
    · rw [u z,Nat.zero_mul]; omega
    rw [Nat.min_eq_left (by omega),Nat.add_mul] at h
    omega
  rw [upper,Nat.zero_mul]; omega

theorem coarse (s : Rope) (v : Safe s) {n : Nat} (e : s.items.length=3*n) (a : Nat) :
    upper ((n/(a+1)).log2+1) s ≤ 3*(a+1) := by
  let z := (n/(a+1)).log2+1
  have h : n < 2^z*(a+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mp Nat.lt_log2_self
  have q := upper_le z v
  rw [e] at q
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^z from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc 3,Nat.mul_comm (a+1)]
  change upper z s * 2^z ≤ _
  omega

end Two.Output
