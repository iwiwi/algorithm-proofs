module

public import Interval.Revise
public import Interval.Order

@[expose] public section

namespace Interval

structure Frame where
  rank : Nat
  bag : Bag
  patch : Patch
deriving Repr

abbrev Frames := List Frame

def members : Frames → Pool
  | [] => []
  | b :: bs => b.bag.items ++ members bs

def patches (s : Frames) : Stack := s.map Frame.patch

def Chain (d : Nat) : Frames → Pool → Nat → Prop
  | [], p, c => p = [] ∧ c = 0
  | b :: bs, p, c =>
    Zone d 0 (height d) p ∧ b.bag.well d ∧
    ∃ f A cl cb, Chain d bs (baseOf f p) cb ∧
      b.bag.items.Perm (batchOf f p) ∧
      Layer d 0 (height d) p f b.patch A cl ∧ c = cl + cb

variable {d c : Nat} {p : Pool} {b : Frame} {s : Frames}

theorem Chain.zone (chain : Chain d s p c) : Zone d 0 (height d) p := by
  cases s with
  | nil =>
    rw [chain.1]
    exact ⟨by simp [height, Nat.pow_add], .nil, by simp⟩
  | cons => exact chain.1

theorem Chain.index (chain : Chain d s p c) : Index d 0 (height d) p (patches s) := by
  induction s generalizing p c with
  | nil =>
    rw [chain.1]
    exact Index.nil _ _ _
  | cons b bs ih =>
    obtain ⟨_, _, f, A, cl, cb, prev, _, layer, _⟩ := chain
    exact layer.stack (ih prev)

theorem Chain.perm (chain : Chain d s p c) : (members s).Perm p := by
  induction s generalizing p c with
  | nil => rw [chain.1]; exact .nil
  | cons b bs ih =>
    obtain ⟨_, _, f, A, cl, cb, prev, localPerm, layer, _⟩ := chain
    exact (localPerm.append (ih prev)).trans (List.filter_append_perm f p)

def report (s : Frames) : Nat := (peek 0 (patches s) 0).count

theorem Chain.answer (chain : Chain d s p c) : Optimal p 0 (report s) := by
  have e := chain.index.root 0 (Nat.zero_le _)
  have zero : limit d 0 = 0 := Nat.zero_div _
  rw [zero] at e
  rw [report, e]
  exact scan_optimal chain.zone.sorted _

structure Update where
  frames : Frames
  work : Nat
deriving Repr

def push (d r : Nat) (xs : Pool) (s : Frames) : Update :=
  let z := build d 0 (height d) xs (patches s)
  ⟨⟨r, Bag.pack 0 d xs, z.patch⟩ :: s, 1 + xs.length + z.work⟩

def factor (d : Nat) := fee d (height d) + 2

theorem push_ok {xs : Pool} (r : Nat) (ch : Chain d s p c)
    (fit : FitsWord d (xs ++ p)) :
    ∃ q c', Chain d (push d r xs s).frames q c' ∧ q.Perm (xs ++ p) ∧
      (Bag.pack 0 d xs).items.length = xs.length ∧
      (push d r xs s).work + c' ≤ c + 2 + factor d * xs.length := by
  let q := orderByEnd d (xs ++ p)
  have perm := order_perm d (xs ++ p)
  have z := ordered_zone fit
  obtain ⟨f, valid, eq⟩ := split_fresh fit.1 perm
  have same : baseOf f q = p := (z.filter _).order.unique ch.zone.order eq
  have prev : Chain d s (baseOf f q) c := same.symm ▸ ch
  obtain ⟨A, cl, layer, _, bill⟩ := build_valid z prev.index valid.symm
  obtain ⟨bag, contents⟩ := Bag.pack_ok (p := xs) (a := 0) d fit.1.parts.1
    (fun i hi => ⟨Nat.zero_le _, by simpa using (fit.2 i (List.mem_append.mpr (.inl hi))).1⟩)
  refine ⟨q, cl + c, ⟨z, bag, f, A, cl, c, prev, contents.trans valid.symm, layer, rfl⟩,
    perm, ?_, ?_⟩
  · exact contents.length_eq
  · simp only [push, factor, Nat.add_mul]
    omega

end Interval
