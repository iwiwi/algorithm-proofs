module
public import Reach.RailStable

@[expose] public section

/-! Bottom-up repair ledger, keyed by ordered level and class identifiers. Only selected light stations issue a write. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

abbrev Overlay := Tree Relay.Entry
abbrev Write := Nat × Relay.Entry
def read (base : Bank) (t : Overlay) (k i : Nat) :=
  (t.get (pair k i)).getD (bankGet base k i,Promote.blank)

def targets (S T B P a b k) :=
  (impact S T k P).filter (fun i => test S T B a b k i)
def stamp (S T f B k i) := (pair k i,full S T f B k i)
def batchAt (S T f B P a b k) :=
  (targets S T B P a b k).map (stamp S T f B k)
def changes (S T f B P a b d) :=
  (List.range d).flatMap (batchAt S T f B P a b)
def fixUp (S T f B P a b d) (t : Overlay) :=
  (changes S T f B P a b d).foldl Tree.save t

def Correct (S T f B a b d) (base : Bank) (t : Overlay) :=
  ∀ k < d, ∀ i, present S T k i → light S T B a b k i →
    read base t k i = full S T f B k i

variable {B C P : List Nat} {base : Bank} {t : Overlay} {g : Flux.Signal Nat} {d : Nat}

theorem origin (S T f a b d) : Correct S T f [] a b d (bank S T f d) .tip := by
  intro k u i m _
  rw [read,Tree.tip_get,Option.getD_none,bank_read _ u m,empty_entry]

theorem one_more (S T f B P a b d t) : fixUp S T f B P a b (d+1) t =
    (batchAt S T f B P a b d).foldl Tree.save (fixUp S T f B P a b d t) := by
  simp [fixUp,changes,List.range_succ,List.foldl_append]

theorem selected : i ∈ targets S T B P a b k ↔ i ∈ impact S T k P ∧ light S T B a b k i := by
  rw [targets,List.mem_filter,test_true]

theorem changed {w : Write} :
    w ∈ changes S T f B P a b d ↔
      ∃ k < d, ∃ i ∈ targets S T B P a b k, stamp S T f B k i = w := by
  simp [changes,batchAt]

theorem change_key {e : Relay.Entry} :
    (pair k i,e) ∈ changes S T f B P a b d ↔
      k < d ∧ i ∈ targets S T B P a b k ∧ e = full S T f B k i := by
  rw [changed]
  constructor
  · rintro ⟨l,u,j,m,h⟩
    obtain ⟨z,a⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := pair_inj z
    exact ⟨u,m,a.symm⟩
  rintro ⟨u,h,rfl⟩; exact ⟨_,u,_,h,rfl⟩

theorem untouched {l : List Write} (s : Overlay) (n : Nat)
    (h : ∀ e, (n,e) ∉ l) : (l.foldl Tree.save s).get n = s.get n := by
  induction l generalizing s with
  | nil => rfl
  | cons z l ih =>
    rw [List.foldl_cons,ih _ (fun _ m => h _ (.tail _ m)),Tree.save,Tree.get_set]
    have t : n ≠ z.1 := by
      rintro rfl
      exact h z.2 (.head _)
    simp [Ne.symm t]

theorem Correct.advance (z : Correct S T f B a b d base t)
    (q : Ready S T R) (e : Change S T f g B C P) :
    Correct S T g C a b d base (fixUp S T g C P a b d t) := by
  intro k u i m l
  by_cases h : i ∈ impact S T k P
  · have s : (pair k i,full S T g C k i) ∈ changes S T g C P a b d :=
      change_key.mpr ⟨u,selected.mpr ⟨h,l⟩,rfl⟩
    rw [read,fixUp,get_fold_save _ (.inl s) (fun _ p => (change_key.mp p).2.2),Option.getD_some]
  have r : ∀ y, (pair k i,y) ∉ changes S T g C P a b d :=
    fun _ y => h (selected.mp (change_key.mp y).2.1).1
  rw [read,fixUp,untouched _ _ r]
  exact (z k u i m (e.earlier l)).trans (e.stable q h)

theorem Correct.less (z : Correct S T f B a b d base t) (u : n ≤ d) :
    Correct S T f B a b n base t :=
  fun k l => z k (Nat.lt_of_lt_of_le l u)

end
end Reach.Rails
