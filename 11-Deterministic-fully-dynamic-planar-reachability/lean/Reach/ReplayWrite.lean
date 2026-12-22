module
public import Reach.ReplayBook

@[expose] public section

/-! Cache writes use the already completed lower level. The proof does not depend on the order among keys of one level. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Rails Alg Bracket
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b d : Nat}
  {B C P : List Nat} {f g : Flux.Signal Nat} {Z : Overlay}

def Consistent (S T f B a b d Z) := ∀ k < d, ∀ i,
  present S T k i → light S T B a b k i → Rails.read .tip Z k i = entry S T f B k i

def writes (S T f B D Z) (k : Nat) (J : List Nat) :=
  J.map fun i => (pair k i,perform S T f B D Z k i)

def fill (S : Foil.Sheet) (T : Foil.Tags) (f : Flux.Signal Nat) (B : List Nat) (D : Book) (J : Nat → List Nat) (Z : Overlay) : Nat → Overlay
  | 0 => Z
  | k+1 =>
    let Q := fill S T f B D J Z k
    (writes S T f B D Q k (J k)).foldl Tree.save Q

variable {J : Nat → List Nat} {D : Book} {L : List Nat}

theorem write_key {e : Relay.Entry} :
    (pair m i,e) ∈ writes S T f B D Z k L ↔
      m = k ∧ i ∈ L ∧ e = perform S T f B D Z k i := by
  simp only [writes,List.mem_map,Prod.mk.injEq,pair_iff]
  grind

theorem stays (h : m = k → i ∉ L) :
    Rails.read .tip ((writes S T f B D Z k L).foldl Tree.save Z) m i =
      Rails.read .tip Z m i := by
  rw [Rails.read,untouched _ _ (fun _ e => h (write_key.mp e).1 (write_key.mp e).2.1)]
  rfl

theorem saved (h : i ∈ L) :
    Rails.read .tip ((writes S T f B D Z k L).foldl Tree.save Z) k i =
      perform S T f B D Z k i := by
  rw [Rails.read,get_fold_save _ (.inl (write_key.mpr ⟨rfl,h,rfl⟩))
    (fun _ p => (write_key.mp p).2.2),Option.getD_some]

theorem higher (u : k ≤ m) :
    Rails.read .tip (fill S T f B D J Z k) m i = Rails.read .tip Z m i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fill]
    rw [stays (by omega),ih (by omega)]

theorem complete (q : Ready S T R) (l : Legal S T B) (u : k ≤ d)
    (ready : ∀ m < k, ∀ i, present S T m i → light S T B a b m i →
      i ∉ J m → Rails.read .tip Z m i = entry S T f B m i) :
    Consistent S T f B a b k (fill S T f B (book S T d) J Z k) := by
  induction k with
  | zero => intro m t; omega
  | succ k ih =>
    have old := ih (by omega) (fun m p => ready m (Nat.lt_succ_of_lt p))
    intro m p i live ok
    simp only [fill]
    by_cases t : m = k
    · subst m
      by_cases h : i ∈ J k
      · rw [saved h]
        exact perform_eq u live (fun _ c => old _ (child_lt c) _ (q.valid c)
          (q.light_child l c ok))
      rw [stays (fun _ => h),higher (Nat.le_refl _)]
      exact ready k p i live ok h
    rw [stays (fun r => False.elim (t r))]
    exact old m (by omega) i live ok

end Reach.Replay
