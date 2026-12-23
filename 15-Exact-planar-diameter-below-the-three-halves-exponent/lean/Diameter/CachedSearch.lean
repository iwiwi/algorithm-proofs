module

public import Diameter.Cursor

@[expose] public section

/-!
# Reusing the cache across goals

The fixed prefix of the handle array holds the same cliques on every
query. Additional handles hold a single seed arc apiece. They are
rescanned directly. A previously seen prefix never needs recomputing
even if the first absolute distance is different.
-/

namespace Diameter.Search.Memo

open Engine Bid

def signal (fixed : Nat) (blocks : Array Block) : Signal Cache Cursor :=
  fun j s c x =>
    let b := load blocks j
    if j < fixed then (visit b s c x).add 2
    else
      let t := solve b (x::c.path)
      ⟨(s,⟨0,0,x::c.path⟩,t.out),t.work+3⟩

def bank (fixed m j : Nat) (s : Cache) := if j < fixed then funds (missPrice m) s else 0

def known (fixed : Nat) (b : Network) (sets : Nat → List (List Bid)) (j : Nat) (s : Cache) :=
  j < fixed → Sound (b j) (sets j) s

def ongoing (fixed : Nat) (b : Network) (sets : Nat → List (List Bid)) (j : Nat)
    (xs : List Bid) (s : Cache) (c : Cursor) :=
  if j < fixed then Live (b j) (sets j) xs s c else c.path = restrict (b j) xs

def fee (w : Nat) := overhead w + solveFee 1 2 + 7

structure Valid (fixed n h m K W w : Nat) (blocks : Array Block)
    (sets : Nat → List (List Bid)) (d : Nat → Int) : Prop where
  static : ∀ j, j < 2^h → j < fixed → (load blocks j).length ≤ m ∧
    (sets j).length ≤ K ∧ Allowed (load blocks j) n d (sets j)
  seeds : ∀ j, j < 2^h → ¬ j < fixed → (load blocks j).length ≤ 1
  prices : ∀ v, v ≤ n → (d v).natAbs ≤ W
  room : Room n w K W

variable {fixed n h m K W w : Nat} {blocks : Array Block}
  {sets : Nat → List (List Bid)} {d : Nat → Int} {a : Jobs}

def law (v : Valid fixed n h m K W w blocks sets d) :
    Law (load blocks) n h d (signal fixed blocks)
      (known fixed (load blocks) sets) (bank fixed m) (fee w) where
  current := ongoing fixed (load blocks) sets
  start j _ s ok := by
    rw [ongoing]
    split
    next e => exact start (ok e)
    next => rfl
  idle j _ x xs s c no live := by
    rw [ongoing] at live ⊢
    by_cases h : j < fixed
    · rw [ite_eq_left h] at live ⊢
      exact idle live no
    · rw [ite_eq_right h] at live ⊢
      rw [restrict_same no]
      exact live
  step j hj x xs s c touch hist live := by
    by_cases hit : j < fixed
    · obtain ⟨b,k,yes⟩ := v.static j hj hit
      rw [ongoing,ite_eq_left hit] at live
      obtain ⟨t,u,p⟩ := visit_spec live touch hist v.prices k v.room b yes
      simp only [signal,hit,ite_true,Meter.add_out,Meter.add_work,ongoing,bank,fee]
      exact ⟨t,u,by omega⟩
    · have b := v.seeds j hj hit
      rw [ongoing,ite_eq_right hit] at live
      have t := restrict_more touch xs
      rw [←live] at t
      obtain ⟨u,p⟩ := solve_spec (load blocks j) (restrict_unique hist.1.1 (load blocks j))
      have z := u.change (restrict_offer _ _)
      have k := solveFee_mono b (Nat.le_trans (restrict_length hist.1.1 (load blocks j))
        (Nat.mul_le_mul_left 2 b))
      rw [t] at z p k
      rw [Nat.mul_one] at k
      simp only [signal,hit,ite_false,ongoing,bank,fee]
      exact ⟨t.symm,z,by omega⟩

theorem run_spec {s : Trie Cache} (v : Valid fixed n h m K W w blocks sets d)
    (index : Indexed (load blocks) a h n) (lab : Labels (load blocks) n d)
    (ready : Law.Ready s h (known fixed (load blocks) sets)) :
    let z := Engine.run (signal fixed blocks) h a n s
    Law.Ready z.out.cache h (known fixed (load blocks) sets) ∧
    (z.out.labels.map Bid.dst).Perm (List.range (n+1)) ∧
    (∀ x ∈ z.out.labels, x.cost = d x.dst) ∧
    z.work+wealth (bank fixed m) s (2^h) ≤
      Law.charge a n h (fee w)+wealth (bank fixed m) z.out.cache (2^h) := by
  obtain ⟨f,p,y,work⟩ := (law v).run_spec index lab ready
  refine ⟨?_,p,y,work⟩
  intro j hj hit
  obtain ⟨t,live⟩ := f.last _ hj
  simp only [law,ongoing,hit,ite_true] at live
  exact live.sound

theorem wealth_bound {s : Trie Cache} {b : Network} {r : Nat}
    (ready : Law.Ready s h (known fixed b sets))
    (bound : ∀ j, j < 2^h → j < fixed → (sets j).length ≤ K) (size : r ≤ 2^h) :
    wealth (bank fixed m) s r ≤ min r fixed * (missPrice m*K) := by
  induction r with
  | zero => simp [wealth]
  | succ r ih =>
    have q := ih (by omega)
    rw [wealth,bank]
    by_cases yes : r < fixed
    · have h := (ready r size yes).count
      have k := Nat.mul_le_mul_left (missPrice m) (Nat.le_trans h (bound r size yes))
      rw [ite_eq_left yes,funds,Nat.min_eq_left yes,Nat.succ_mul]
      rw [Nat.min_eq_left (Nat.le_of_lt yes)] at q
      omega
    · rw [ite_eq_right yes,Nat.add_zero,Nat.min_eq_right (by omega)]
      rwa [Nat.min_eq_right (by omega)] at q

end Diameter.Search.Memo
