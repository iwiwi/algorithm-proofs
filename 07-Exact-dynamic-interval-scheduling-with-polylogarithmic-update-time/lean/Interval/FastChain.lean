module

public import Interval.FastRevise

@[expose] public section

/-!
A frame owns its batch and one persistent prefix version. Its arena is
charged for all local work since creation. The parameter a counts edit
slots in more recent frames. On a deletion the clock ticks even when
the new rank-zero batch is empty.
-/
namespace Interval.Fast

structure Frame where
  rank : Nat
  bag : Bag
  patch : Book
  used : Nat
deriving Repr

abbrev Frames := List Frame

def members : Frames → Pool
  | [] => []
  | b :: bs => b.bag.items ++ members bs

def usage : Frames → Nat
  | [] => 0
  | b :: bs => b.used + usage bs

def current : Frames → Atlas
  | [] => .empty
  | b :: _ => b.patch.full

def factor (d : Nat) := fee (height d) + 2

/-- The two allowances per newer slot cover one possible update to a
frame and one possible decrease in the number of live batch items. -/
def Space (d a : Nat) (b : Frame) (cl : Nat) : Prop :=
  b.used + cl ≤ 2 + factor d * (b.bag.items.length + 2*a)

def Chain (d : Nat) : Nat → Frames → Pool → Nat → Prop
  | _, [], p, c => p = [] ∧ c = 0
  | a, b :: bs, p, c =>
    Zone d 0 (height d) p ∧ b.bag.well d ∧
    ∃ f A cl cb, Chain d (a+2^b.rank) bs (baseOf f p) cb ∧
      b.bag.items.Perm (batchOf f p) ∧
      Layer d 0 (height d) p f b.patch A cl ∧ Space d a b cl ∧ c = cl + cb

variable {d a c : Nat} {p : Pool} {b : Frame} {s : Frames}

theorem Chain.older {a' : Nat} (chain : Chain d a s p c) (aa : a ≤ a') :
    Chain d a' s p c := by
  induction s generalizing a a' p c with
  | nil => exact chain
  | cons b bs ih =>
    obtain ⟨z, w, f, A, cl, cb, prev, perm, layer, mem, eq⟩ := chain
    exact ⟨z, w, f, A, cl, cb, ih prev (by omega), perm, layer,
      Nat.le_trans mem (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 2), eq⟩

theorem Chain.zone (chain : Chain d a s p c) : Zone d 0 (height d) p := by
  cases s with
  | nil =>
    rw [chain.1]
    exact ⟨by simp [height, Nat.pow_add], .nil, by simp⟩
  | cons => exact chain.1

theorem Chain.index (chain : Chain d a s p c) : Index d 0 (height d) p (current s) := by
  cases s with
  | nil =>
    rw [chain.1]
    exact Index.empty _ _ _
  | cons b bs =>
    obtain ⟨_, _, f, A, cl, cb, _, _, layer, _⟩ := chain
    exact layer.index

theorem Chain.perm (chain : Chain d a s p c) : (members s).Perm p := by
  induction s generalizing a p c with
  | nil => rw [chain.1]; exact .nil
  | cons b bs ih =>
    obtain ⟨_, _, f, A, cl, cb, prev, localPerm, layer, _⟩ := chain
    exact (localPerm.append (ih prev)).trans (List.filter_append_perm f p)

def report (s : Frames) : Nat := ((current s).top.edge.getD ⟨0,0⟩).count

theorem Chain.answer (chain : Chain d a s p c) : Optimal p 0 (report s) := by
  have e := chain.index.root
  have zero : limit d 0 = 0 := Nat.zero_div _
  rw [zero] at e
  have val := e.2 0 (Nat.le_refl _)
  unfold Grid.readAt at val
  rw [report, Grid.edge_eq e.1 (Nat.le_refl _), val]
  exact scan_optimal chain.zone.sorted _

structure Update where
  frames : Frames
  work : Nat
deriving Repr

def push (d r : Nat) (xs : Pool) (s : Frames) : Update :=
  let z := build d 0 (height d) xs (current s)
  let w := 1 + xs.length + z.work
  ⟨⟨r, Bag.pack 0 d xs, z.patch, w⟩ :: s, w⟩

theorem push_ok {xs : Pool} (r : Nat) (ch : Chain d (2^r) s p c)
    (fit : FitsWord d (xs ++ p)) :
    ∃ q c', Chain d 0 (push d r xs s).frames q c' ∧ q.Perm (xs ++ p) ∧
      (Bag.pack 0 d xs).items.length = xs.length ∧
      (push d r xs s).work + c' ≤ c + 2 + factor d * xs.length := by
  let q := orderByEnd d (xs ++ p)
  have perm := order_perm d (xs ++ p)
  have z := ordered_zone fit
  obtain ⟨f, valid, eq⟩ := split_fresh fit.1 perm
  have same : baseOf f q = p := (z.filter _).order.unique ch.zone.order eq
  have prev : Chain d (0+2^r) s (baseOf f q) c := by rw [Nat.zero_add, same]; exact ch
  obtain ⟨A, cl, layer, _, bill⟩ := build_valid z prev.index valid.symm
  obtain ⟨bag, contents⟩ := Bag.pack_ok (p := xs) (a := 0) d fit.1.parts.1
    (fun i hi => ⟨Nat.zero_le _, by simpa using (fit.2 i (List.mem_append.mpr (.inl hi))).1⟩)
  refine ⟨q, cl + c, ⟨z, bag, f, A, cl, c, prev, contents.trans valid.symm, layer, ?_, rfl⟩,
    perm, contents.length_eq, ?_⟩
  · simp only [Space, factor, Nat.add_mul, contents.length_eq, Nat.mul_zero, Nat.add_zero]
    omega
  · simp only [push, factor, Nat.add_mul]
    omega

end Interval.Fast
