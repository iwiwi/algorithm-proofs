module

public import Interval.Chain

@[expose] public section

namespace Interval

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

def liftDelete (d : Nat) (j : Job) (b : Frame) (bag : Bag) (s : Frames) (u : Update) :
    Update :=
  let z := revise d 0 (height d) j b.patch (patches s) (patches u.frames)
  ⟨⟨b.rank, bag, z.patch⟩ :: u.frames, 1 + z.work + u.work⟩

def pop (d k : Nat) : Frames → Option (Job × Update)
  | [] => none
  | b :: bs =>
    match b.bag.take k with
    | some (i, bag) => some (i, liftDelete d i b bag bs ⟨bs, 0⟩)
    | none => (pop d k bs).map fun (i, u) => (i, liftDelete d i b b.bag bs u)

variable {d k c : Nat} {b : Frame} {s : Frames} {p : Pool} {f : Fresh}

theorem base_without (p : Pool) (f : Fresh) (k : Nat) :
    baseOf f (without p k) = without (baseOf f p) k := filters_swap _ _ _

theorem batch_without (p : Pool) (f : Fresh) (k : Nat) :
    batchOf f (without p k) = without (batchOf f p) k := filters_swap _ _ _

theorem lift_ok {u : Update} {i : Job} {bag : Bag} {A : List Nat} {cl cb cn : Nat}
    (zone : Zone d 0 (height d) p)
    (exc : Excise p i (without p k))
    (layer : Layer d 0 (height d) p f b.patch A cl)
    (base : Chain d s (baseOf f p) cb)
    (newBase : Chain d u.frames (baseOf f (without p k)) cn)
    (wb : bag.well d)
    (contents : bag.items.Perm (batchOf f (without p k)))
    (bound : u.work + cn ≤ cb + factor d * s.length)
    (small : bag.items.length ≤ b.bag.items.length)
    (rank : Shrunk s u.frames) :
    ∃ c', Chain d (liftDelete d i b bag s u).frames (without p k) c' ∧
      (liftDelete d i b bag s u).work + c' ≤ cl + cb + factor d * (b :: s).length ∧
      Shrunk (b :: s) (liftDelete d i b bag s u).frames := by
  obtain ⟨D, cd, ok, _, _, _, _, bill⟩ := revise_valid zone exc layer base.index newBase.index
  refine ⟨cd + cn, ⟨exc.zone zone, wb, f, D, cd, cn, newBase, contents, ok, rfl⟩,
    ?_, .cons rfl small rank⟩
  simp only [List.length_cons, Nat.mul_succ, liftDelete]
  unfold factor at *
  omega

theorem pop_ok (ch : Chain d s p c) (unique : Unique p) (present : k ∈ p.map Job.key) :
    ∃ i u c', pop d k s = some (i, u) ∧ i.key = k ∧ i ∈ p ∧
      Chain d u.frames (without p k) c' ∧
      u.work + c' ≤ c + factor d * s.length ∧ Shrunk s u.frames := by
  induction s generalizing p c with
  | nil => rw [ch.1] at present; contradiction
  | cons b bs ih =>
    obtain ⟨z, bag, f, A, cl, cb, base, perm, layer, eq⟩ := ch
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
      have tail : Chain d bs (baseOf f (without p k)) cb := by rw [same]; exact base
      have newBag : g.items.Perm (batchOf f (without p k)) := by
        rw [batch_without, erase]
        exact without_perm _ perm
      have small : g.items.length ≤ b.bag.items.length := by
        rw [erase]
        exact List.filter_sublist.length_le
      obtain ⟨cn, valid, bill, shrunk⟩ :=
        lift_ok (u := ⟨bs, 0⟩) z exc layer base tail well newBag (by simp) small (.refl bs)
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
        lift_ok (u := step) z exc layer base updated bag same cost (Nat.le_refl _) down
      rw [found]
      exact ⟨i, _, cn, rfl, key, mem, valid, bill, shrunk⟩

end Interval
