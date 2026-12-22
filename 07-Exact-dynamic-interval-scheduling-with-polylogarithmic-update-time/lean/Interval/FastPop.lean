module

public import Interval.FastChain

@[expose] public section

namespace Interval.Fast

/-- Removing a job preserves all batch ranks and never increases any live
batch size. -/
inductive Shrunk : Frames → Frames → Prop where
  | nil : Shrunk [] []
  | cons {b a : Frame} {s t : Frames} :
    a.rank = b.rank → a.bag.items.length ≤ b.bag.items.length →
    Shrunk s t → Shrunk (b :: s) (a :: t)

theorem Shrunk.refl (s : Frames) : Shrunk s s := by
  induction s with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl (Nat.le_refl _) ih

theorem Shrunk.length {s t : Frames} (h : Shrunk s t) : t.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

def liftDelete (d : Nat) (j : Job) (b : Frame) (bag : Bag) (u : Update) :
    Update :=
  let z := revise d 0 (height d) j b.patch (current u.frames)
  ⟨⟨b.rank, bag, z.patch, b.used + (1 + z.work)⟩ :: u.frames, 1 + z.work + u.work⟩

def pop (d k : Nat) : Frames → Option (Job × Update)
  | [] => none
  | b :: bs =>
    match b.bag.take k with
    | some (i, bag) => some (i, liftDelete d i b bag ⟨bs, 0⟩)
    | none => (pop d k bs).map fun (i, u) => (i, liftDelete d i b b.bag u)

variable {d a k c : Nat} {b : Frame} {s : Frames} {p : Pool} {f : Fresh}

theorem lift_ok {u : Update} {i : Job} {bag : Bag} {A : List Nat} {cl cb cn : Nat}
    (zone : Zone d 0 (height d) p)
    (exc : Excise p i (without p k))
    (layer : Layer d 0 (height d) p f b.patch A cl)
    (mem : Space d a b cl)
    (newBase : Chain d (a+2^b.rank+1) u.frames (baseOf f (without p k)) cn)
    (wb : bag.well d)
    (contents : bag.items.Perm (batchOf f (without p k)))
    (bound : u.work + cn ≤ cb + factor d * s.length)
    (small : bag.items.length ≤ b.bag.items.length)
    (drop : b.bag.items.length ≤ bag.items.length + 1)
    (rank : Shrunk s u.frames) :
    ∃ c', Chain d (a+1) (liftDelete d i b bag u).frames (without p k) c' ∧
      (liftDelete d i b bag u).work + c' ≤ cl + cb + factor d * (b :: s).length ∧
      Shrunk (b :: s) (liftDelete d i b bag u).frames := by
  obtain ⟨D, cd, ok, _, _, _, _, bill⟩ := revise_valid zone exc layer newBase.index
  rw [show a+2^b.rank+1 = a+1+2^b.rank by omega] at newBase
  refine ⟨cd + cn, ⟨exc.zone zone, wb, f, D, cd, cn, newBase, contents, ok, ?_, rfl⟩,
    ?_, .cons rfl small rank⟩
  · have more := Nat.mul_le_mul_left (factor d)
      (show b.bag.items.length + 2*a + 1 ≤ bag.items.length + 2*(a+1) by omega)
    rw [Nat.mul_succ] at more
    have pay : 1 + (revise d 0 (height d) i b.patch (current u.frames)).work + cd ≤
        factor d + cl := by unfold factor; omega
    unfold Space at mem ⊢
    try simp only
    omega
  · simp only [List.length_cons, Nat.mul_succ, liftDelete]
    unfold factor at *
    omega

theorem pop_ok (ch : Chain d a s p c) (unique : Unique p) (present : k ∈ p.map Job.key) :
    ∃ i u c', pop d k s = some (i, u) ∧ i.key = k ∧ i ∈ p ∧
      Chain d (a+1) u.frames (without p k) c' ∧
      u.work + c' ≤ c + factor d * s.length ∧ Shrunk s u.frames := by
  induction s generalizing a p c with
  | nil => rw [ch.1] at present; contradiction
  | cons b bs ih =>
    obtain ⟨z, bag, f, A, cl, cb, base, perm, layer, budget, eq⟩ := ch
    subst c
    have hp := List.filter_append_perm f p
    have counts := unique.perm hp.symm
    have spec := Bag.take_ok k bag
    rw [pop]
    cases e : b.bag.take k <;> rw [e, Bag.Removal] at spec
    case some result =>
      obtain ⟨i, g⟩ := result
      obtain ⟨hit, key, well, erase⟩ := spec
      have member : i ∈ p := (List.mem_filter.mp (perm.subset hit)).1
      have exc : Excise p i (without p k) := key ▸ unique_removal unique member
      have same : baseOf f (without p k) = baseOf f p := by
        rw [base_without, ← key]
        exact (counts.parts.2.2 i (perm.subset hit)).skip
      have tail : Chain d (a+2^b.rank+1) bs (baseOf f (without p k)) cb := by
        rw [same]; exact base.older (by omega)
      have newBag : g.items.Perm (batchOf f (without p k)) := by
        rw [batch_without, erase]
        exact without_perm _ perm
      have small : g.items.length ≤ b.bag.items.length := by
        rw [erase]
        exact List.filter_sublist.length_le
      have drop : b.bag.items.length ≤ g.items.length + 1 := by
        have one : Excise (batchOf f p) i (batchOf f (without p k)) :=
          exc.pass (List.mem_filter.mp (perm.subset hit)).2
        rw [perm.length_eq, newBag.length_eq]
        obtain ⟨left, right, eq1, eq2⟩ := one
        rw [eq1, eq2, List.length_append, List.length_cons, List.length_append]
        omega
      obtain ⟨cn, valid, bill, shrunk⟩ :=
        lift_ok (u := ⟨bs, 0⟩) (cb := cb) z exc layer budget tail well newBag (by simp) small drop (.refl bs)
      exact ⟨i, _, cn, rfl, key, member, valid, bill, shrunk⟩
    case none =>
      have miss : Miss (batchOf f p) k := fun i hi => spec i (perm.symm.subset hi)
      have tailHit : k ∈ (baseOf f p).map Job.key := by
        have m := (hp.symm.map Job.key).subset present
        rw [List.map_append] at m
        exact (List.mem_append.mp m).resolve_left miss.notin
      obtain ⟨i, step, cs, found, key, inBase, updated, cost, down⟩ :=
        ih base counts.parts.2.1 tailHit
      have mem := (List.mem_filter.mp inBase).1
      have exc : Excise p i (without p k) := key ▸ unique_removal unique mem
      rw [← base_without] at updated
      have same : b.bag.items.Perm (batchOf f (without p k)) := by
        rw [batch_without, miss.skip]; exact perm
      obtain ⟨cn, valid, bill, shrunk⟩ :=
        lift_ok (u := step) z exc layer budget updated bag same cost (Nat.le_refl _) (by omega) down
      rw [found]
      exact ⟨i, _, cn, rfl, key, mem, valid, bill, shrunk⟩

end Interval.Fast
