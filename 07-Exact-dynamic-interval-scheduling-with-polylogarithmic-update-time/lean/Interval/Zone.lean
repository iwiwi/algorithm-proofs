module

public import Interval.Charge
public import Interval.Target

@[expose] public section

/-!
A word has d endpoint bits and d handle bits. The binary event index first
orders on finish then on handle. All unused positions are implicit.
-/
namespace Interval

def addr (d : Nat) (j : Job) : Nat := 2^d * j.r + j.key

def limit (d a : Nat) : Nat := a / 2^d

def before (d m : Nat) (j : Job) : Bool := decide (addr d j < m)

def low (d m : Nat) (p : Pool) := p.filter (before d m)
def high (d m : Nat) (p : Pool) := p.filter (fun i => !before d m i)

def Ordered (d : Nat) (p : Pool) := p.Pairwise (fun i j => addr d i < addr d j)

structure Zone (d a h : Nat) (p : Pool) : Prop where
  cap : a + 2^h ≤ 2^d * 2^d
  order : Ordered d p
  range : ∀ j ∈ p, j.key < 2^d ∧ a ≤ addr d j ∧ addr d j < a + 2^h

variable {d a b h m : Nat} {p q : Pool} {i : Job} {f : Fresh}

theorem limit_addr (key : i.key < 2^d) : limit d (addr d i) = i.r := by
  unfold limit addr
  rw [Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt key, Nat.add_zero]

theorem limit_mono (d : Nat) (le : a ≤ b) : limit d a ≤ limit d b :=
  Nat.div_le_div_right le

theorem Zone.width (z : Zone d a h p) : limit d a < 2^d := by
  have ph : 0 < 2^h := Nat.pow_pos (by decide)
  exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by have := z.cap; omega)

theorem Zone.sorted (z : Zone d a h p) : Sorted p :=
  z.order.imp_of_mem fun {i j} ei ej ij => by
    rw [← limit_addr (z.range i ei).1, ← limit_addr (z.range j ej).1]
    exact limit_mono d (Nat.le_of_lt ij)

theorem Zone.starts (z : Zone d a h p) : Starts (limit d a) p := by
  intro j hj
  rw [← limit_addr (z.range j hj).1]
  exact limit_mono d (z.range j hj).2.1

theorem Zone.ends (z : Zone d a h p) : Ends (limit d (a+2^h)) p := by
  intro j hj
  rw [← limit_addr (z.range j hj).1]
  exact limit_mono d (Nat.le_of_lt (z.range j hj).2.2)

theorem Zone.regular (z : Zone d a h p) : Regular (scan p) (limit d a) :=
  regular_scan z.sorted z.starts

theorem Zone.filter (z : Zone d a h p) (g : Job → Bool) : Zone d a h (p.filter g) :=
  ⟨z.cap, z.order.filter g, fun j hj => z.range j (List.mem_filter.mp hj).1⟩

theorem mem_low : i ∈ low d m p ↔ i ∈ p ∧ addr d i < m := by simp [low, before]

theorem mem_high : i ∈ high d m p ↔ i ∈ p ∧ m ≤ addr d i := by simp [high, before]

theorem Zone.lo (z : Zone d a (h+1) p) : Zone d a h (low d (a+2^h) p) := by
  have := z.cap
  rw [Nat.pow_succ] at this
  refine ⟨by omega, z.order.filter _, ?_⟩
  intro j hj
  obtain ⟨mem, le⟩ := mem_low.mp hj
  exact ⟨(z.range j mem).1, (z.range j mem).2.1, le⟩

theorem Zone.hi (z : Zone d a (h+1) p) :
    Zone d (a+2^h) h (high d (a+2^h) p) := by
  have := z.cap
  rw [Nat.pow_succ] at this
  refine ⟨by omega, z.order.filter _, ?_⟩
  intro j hj
  obtain ⟨mem, le⟩ := mem_high.mp hj
  obtain ⟨k, _, he⟩ := z.range j mem
  rw [Nat.pow_succ] at he
  exact ⟨k, le, by omega⟩

theorem Ordered.parts (ord : Ordered d p) (m : Nat) :
    low d m p ++ high d m p = p := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ord
    by_cases h : addr d i < m
    · specialize ih tail
      unfold low high at *
      simp [before, h] at ih ⊢
      exact ih
    · have nil : low d m is = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have := first j hj
        simp [before]
        omega
      have keep := ih tail
      rw [nil, List.nil_append] at keep
      have no : before d m i = false := by simp [before, h]
      simp only [low, high, List.filter_cons, no, Bool.not_false] at nil keep ⊢
      simp [nil, keep]

theorem Zone.single (z : Zone d a 0 p) (m : i ∈ p) : p = [i] := by
  have one : ∀ j ∈ p, addr d j = a := by
    intro j hj
    have := z.range j hj
    simp at this
    omega
  cases p with
  | nil => contradiction
  | cons j js =>
    cases js with
    | nil => simp at m; rw [m]
    | cons k ks =>
      have lt := (List.pairwise_cons.mp z.order).1 k (by simp)
      rw [one j (by simp), one k (by simp)] at lt
      omega

theorem filters_swap (g f : Job → Bool) (p : Pool) :
    (p.filter g).filter f = (p.filter f).filter g := by
  simp only [List.filter_filter]
  congr 1
  funext j
  exact Bool.and_comm _ _

theorem base_low (d m : Nat) (p : Pool) (f : Fresh) :
    low d m (baseOf f p) = baseOf f (low d m p) := filters_swap _ _ _

theorem base_high (d m : Nat) (p : Pool) (f : Fresh) :
    high d m (baseOf f p) = baseOf f (high d m p) := filters_swap _ _ _

theorem batch_low (d m : Nat) (p : Pool) (f : Fresh) :
    low d m (batchOf f p) = batchOf f (low d m p) := filters_swap _ _ _

theorem batch_high (d m : Nat) (p : Pool) (f : Fresh) :
    high d m (batchOf f p) = batchOf f (high d m p) := filters_swap _ _ _

theorem parts_length (d m : Nat) (p : Pool) :
    (low d m p).length + (high d m p).length = p.length := by
  simpa [low, high] using (List.filter_append_perm (before d m) p).length_eq

def Excise {α : Type} [LT α] (p : Pool α) (i : Job α) (q : Pool α) : Prop :=
  ∃ u v, p = u ++ i :: v ∧ q = u ++ v

theorem Excise.member (e : Excise p i q) : i ∈ p := by
  obtain ⟨u, v, rfl, _⟩ := e
  simp

theorem Excise.sub (e : Excise p i q) : q.Sublist p := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  exact (List.Sublist.refl v).cons i |>.append_left u

theorem Excise.zone (e : Excise p i q) (z : Zone d a h p) : Zone d a h q :=
  ⟨z.cap, z.order.sublist e.sub, fun j m => z.range j (e.sub.subset m)⟩

theorem Excise.pass (e : Excise p i q) {g : Fresh} (ok : g i = true) :
    Excise (p.filter g) i (q.filter g) := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  exact ⟨u.filter g, v.filter g, by simp [ok], by simp⟩

theorem Excise.skip (e : Excise p i q) {g : Fresh} (no : g i = false) :
    p.filter g = q.filter g := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  simp [no]

theorem Excise.left (e : Excise p i q) (test : addr d i < m) :
    Excise (low d m p) i (low d m q) ∧ high d m p = high d m q := by
  exact ⟨e.pass (g := before d m) (by simp [before, test]),
    e.skip (g := fun j => !before d m j) (by simp [before, test])⟩

theorem Excise.right (e : Excise p i q) (test : ¬addr d i < m) :
    low d m p = low d m q ∧ Excise (high d m p) i (high d m q) := by
  exact ⟨e.skip (g := before d m) (by simp [before, test]),
    e.pass (g := fun j => !before d m j) (by simp [before, test])⟩

theorem Excise.change (e : Excise p i q) (z : Zone d a h p) {G A : List Nat}
    (keep : G ⊆ A) (add : i.r ∈ A) (room : A.length ≤ G.length + 1) :
    Change (limit d a) p q (imageOf p G) (imageOf q A) (scan q i.r).last := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  have b : Ends i.r u := fun j hj =>
    (List.pairwise_append.mp z.sorted).2.2 j hj i (by simp)
  rw [scan_ghost v b]
  exact change_of_delete z.sorted z.starts keep add room

theorem Excise.leaf (e : Excise p i q) (z : Zone d a 0 p) : q = [] := by
  have s := z.single e.member
  obtain ⟨u, v, rfl, rfl⟩ := e
  have := congrArg List.length s
  simp at this
  apply List.eq_nil_of_length_eq_zero
  rw [List.length_append]
  omega

end Interval
