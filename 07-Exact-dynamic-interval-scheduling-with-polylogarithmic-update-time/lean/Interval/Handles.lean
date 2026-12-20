module

public import Interval.Zone

@[expose] public section

namespace Interval

section
variable {α : Type} [LT α]

def Unique (p : Pool α) : Prop := (p.map Job.key).Nodup
def Miss (p : Pool α) (k : Nat) : Prop := ∀ i ∈ p, i.key ≠ k
def without (p : Pool α) (k : Nat) := p.filter (fun j => j.key != k)

variable {p q : Pool α} {k : Nat} {i : Job α}

theorem Unique.perm (u : Unique p) (perm : p.Perm q) : Unique q :=
  (perm.map Job.key).nodup u

theorem Unique.sub (u : Unique p) (sub : q.Sublist p) : Unique q :=
  List.Nodup.sublist (sub.map _) u

theorem Unique.parts (u : Unique (p ++ q)) : Unique p ∧ Unique q ∧
    ∀ i ∈ p, Miss q i.key := by
  unfold Unique at *
  rw [List.map_append, List.nodup_append] at u
  exact ⟨u.1, u.2.1, fun i ip j jq => Ne.symm
    (u.2.2 i.key (List.mem_map.mpr ⟨i, ip, rfl⟩)
      j.key (List.mem_map.mpr ⟨j, jq, rfl⟩))⟩

theorem Miss.skip (m : Miss p k) : without p k = p :=
  List.filter_eq_self.mpr fun i h => by simp [m i h]

theorem Miss.notin (m : Miss p k) : k ∉ p.map Job.key := by
  intro h
  obtain ⟨j, hj, e⟩ := List.mem_map.mp h
  exact m j hj e

theorem unique_removal (u : Unique p) (hi : i ∈ p) : Excise p i (without p i.key) := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hi
  obtain ⟨_, nd, disj⟩ := u.parts
  have a : Miss s i.key := fun j hj => Ne.symm (disj j hj i (by simp))
  have b : Miss t i.key := by
    unfold Unique at nd
    rw [List.map_cons, List.nodup_cons] at nd
    exact fun j hj e => nd.1 (List.mem_map.mpr ⟨j, hj, e⟩)
  refine ⟨s, t, rfl, ?_⟩
  have l := a.skip
  have r := b.skip
  unfold without at *
  simp [l, r]

theorem without_append (p q : Pool α) (k : Nat) :
    without (p ++ q) k = without p k ++ without q k := List.filter_append _ _

theorem without_perm (k : Nat) (h : p.Perm q) : (without p k).Perm (without q k) :=
  h.filter _

end

variable {p q : Pool} {k : Nat} {i : Job}

/-- A separate sparse handle trie for the live members of a batch.
Every nonempty internal node has a nonempty child. -/
inductive Bag where
  | empty
  | item (j : Job)
  | fork (cut : Nat) (left right : Bag)
deriving Inhabited, Repr

namespace Bag

def items : Bag → Pool
  | .empty => []
  | .item j => [j]
  | .fork _ l r => l.items ++ r.items

def join (m : Nat) (l r : Bag) : Bag :=
  match l, r with
  | .empty, .empty => .empty
  | _, _ => .fork m l r

theorem items_join (m : Nat) (l r : Bag) : (join m l r).items = l.items ++ r.items := by
  cases l <;> cases r <;> rfl

def well : Bag → Nat → Prop
  | .empty, _ | .item _, _ => True
  | .fork _ _ _, 0 => False
  | .fork m l r, h+1 =>
    (l ≠ .empty ∨ r ≠ .empty) ∧ l.well h ∧ r.well h ∧
    (∀ i ∈ l.items, i.key < m) ∧ (∀ i ∈ r.items, m ≤ i.key)

variable {l r t : Bag} {m h : Nat}

theorem well_join (wl : l.well h) (wr : r.well h)
    (lo : ∀ i ∈ l.items, i.key < m) (hi : ∀ i ∈ r.items, m ≤ i.key) :
    (join m l r).well (h+1) := by
  unfold join
  split
  · trivial
  · exact ⟨by grind, wl, wr, lo, hi⟩

def pack (a : Nat) : Nat → Pool → Bag
  | _, [] => .empty
  | 0, i :: _ => .item i
  | h+1, i :: is =>
    let m := a + 2^h
    let test := fun j : Job => decide (j.key < m)
    join m (pack a h ((i :: is).filter test)) (pack m h ((i :: is).filter fun j => !test j))

theorem pack_ok {a : Nat} (h : Nat) (u : Unique p)
    (bound : ∀ j ∈ p, a ≤ j.key ∧ j.key < a + 2^h) :
    (pack a h p).well h ∧ (pack a h p).items.Perm p := by
  induction h generalizing a p with
  | zero =>
    cases p with
    | nil => exact ⟨by trivial, .nil⟩
    | cons i is =>
      cases is with
      | nil => exact ⟨by trivial, .refl _⟩
      | cons j js =>
        have x := bound i (by simp)
        have y := bound j (by simp)
        have eq : i.key = j.key := by simp at x y; omega
        simp [Unique, eq] at u
  | succ h ih =>
    cases p with
    | nil => exact ⟨by trivial, .nil⟩
    | cons i is =>
      let m := a + 2^h
      let test := fun j : Job => decide (j.key < m)
      let xs := i :: is
      have lo : ∀ j ∈ xs.filter test, a ≤ j.key ∧ j.key < m := by
        intro j hj
        obtain ⟨mem, e⟩ := List.mem_filter.mp hj
        exact ⟨(bound j mem).1, of_decide_eq_true e⟩
      have hi : ∀ j ∈ xs.filter (fun k => !test k), m ≤ j.key ∧ j.key < m + 2^h := by
        intro j hj
        obtain ⟨mem, e⟩ := List.mem_filter.mp hj
        simp [test] at e
        have := (bound j mem).2
        rw [Nat.pow_succ] at this
        exact ⟨e, by unfold m; omega⟩
      obtain ⟨wl, pl⟩ := ih (a := a) (u.sub List.filter_sublist) lo
      obtain ⟨wr, pr⟩ := ih (a := m) (u.sub List.filter_sublist) hi
      rw [pack]
      simp only [items_join]
      exact ⟨well_join wl wr (fun j hj => (lo j (pl.subset hj)).2)
        (fun j hj => (hi j (pr.subset hj)).1),
        (pl.append pr).trans (List.filter_append_perm test xs)⟩

def take (k : Nat) : Bag → Option (Job × Bag)
  | .empty => none
  | .item j => if j.key = k then some (j, .empty) else none
  | .fork m l r =>
    if k < m then (take k l).map fun (i, t) => (i, join m t r)
    else (take k r).map fun (i, t) => (i, join m l t)

def Removal (t : Bag) (h k : Nat) : Option (Job × Bag) → Prop
  | none => Miss t.items k
  | some (j, u) =>
    j ∈ t.items ∧ j.key = k ∧ u.well h ∧ u.items = without t.items k

theorem take_ok (k : Nat) (w : t.well h) : Removal t h k (take k t) := by
  induction t generalizing h with
  | empty => simp [take, Removal, Miss, items]
  | item i =>
    rw [take]
    split
    next e => simp [Removal, items, e, well, without]
    next e => simp [Removal, items, Miss, e]
  | fork m l r il ir =>
    cases h with
    | zero => exact False.elim w
    | succ h =>
      obtain ⟨_, wl, wr, lo, hi⟩ := w
      rw [take]
      split
      next left =>
        have miss : Miss r.items k := fun j hj => by have := hi j hj; omega
        have cut := il wl
        cases e : take k l <;> rw [e, Removal] at cut
        case none =>
          intro j hj
          exact (List.mem_append.mp hj).elim (cut j) (miss j)
        case some pr =>
          obtain ⟨i, t⟩ := pr
          obtain ⟨m', key, ok, eq⟩ := cut
          refine ⟨List.mem_append.mpr (.inl m'), key, well_join ok wr ?_ hi, ?_⟩
          · rw [eq]
            exact fun j hj => lo j (List.mem_filter.mp hj).1
          · simp only [items_join, eq, items, without_append, miss.skip]
      next right =>
        have miss : Miss l.items k := fun j hj => by have := lo j hj; omega
        have cut := ir wr
        cases e : take k r <;> rw [e, Removal] at cut
        case none =>
          intro j hj
          exact (List.mem_append.mp hj).elim (miss j) (cut j)
        case some pr =>
          obtain ⟨i, t⟩ := pr
          obtain ⟨m', key, ok, eq⟩ := cut
          refine ⟨List.mem_append.mpr (.inr m'), key, well_join wl ok lo ?_, ?_⟩
          · rw [eq]
            exact fun j hj => hi j (List.mem_filter.mp hj).1
          · simp only [items_join, eq, items, without_append, miss.skip]

/-- Enumeration work includes list concatenations. Height and the live
member count bound it even after nearly every key was erased. -/
def traverse : Bag → Nat
  | .empty | .item _ => 1
  | .fork _ l r => 1 + l.traverse + r.traverse + l.items.length

theorem live (w : t.well h) (e : t ≠ .empty) : 0 < t.items.length := by
  induction t generalizing h with
  | empty => contradiction
  | item => simp [items]
  | fork m l r il ir =>
    cases h with
    | zero => exact False.elim w
    | succ h =>
      obtain ⟨ne, wl, wr, _, _⟩ := w
      simp only [items, List.length_append]
      rcases ne with el | er
      · have := il wl el; omega
      · have := ir wr er; omega

theorem traverse_le (w : t.well h) : t.traverse ≤ 1 + (3*h) * t.items.length := by
  induction t generalizing h with
  | empty | item => simp [traverse]
  | fork m l r il ir =>
    cases h with
    | zero => exact False.elim w
    | succ h =>
      have n := live w (by simp)
      obtain ⟨_, wl, wr, _, _⟩ := w
      have := il wl
      have := ir wr
      simp only [items, List.length_append, traverse, Nat.mul_succ, Nat.add_mul, Nat.mul_add] at n ⊢
      omega

end Bag
end Interval
