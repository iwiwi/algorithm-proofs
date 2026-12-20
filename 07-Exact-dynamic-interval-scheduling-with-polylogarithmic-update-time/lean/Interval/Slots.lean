module

public import Interval.Encode

@[expose] public section

/-!
Sparse slots for the original jobs. Their endpoint values need no
arithmetic. Lookup and change have d+1 levels. Free slots can be reused.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

inductive Slots (τ : Domain) where
  | nil
  | item (v : Option (Job τ.T))
  | fork (l r : Slots τ)

namespace Slots

def left : (Slots τ) → (Slots τ)
  | .fork l _ => l
  | _ => .nil

def right : (Slots τ) → (Slots τ)
  | .fork _ r => r
  | _ => .nil

def value : (Slots τ) → Option (Job τ.T)
  | .item j => j
  | _ => none

def read (s : Slots τ) : Nat → Nat → Option (Job τ.T)
  | 0, _ => s.value
  | d+1, k =>
    if k < 2^d then read s.left d k else read s.right d (k-2^d)

def set (s : Slots τ) (v : Option (Job τ.T)) : Nat → Nat → (Slots τ)
  | 0, _ => .item v
  | d+1, k =>
    if k < 2^d then .fork (set s.left v d k) s.right
    else .fork s.left (set s.right v d (k-2^d))

theorem nil_read (d k : Nat) : read (.nil : Slots τ) d k = none := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [read, left, right, ih]

theorem read_set (s : Slots τ) (v : Option (Job τ.T)) {d k j : Nat}
    (hk : k < 2^d) (hj : j < 2^d) :
    (s.set v d k).read d j = if j = k then v else s.read d j := by
  induction d generalizing k j s with
  | zero =>
    have h : j = k := by simp only [Nat.pow_zero] at *; omega
    rw [if_pos h]; rfl
  | succ d ih =>
    rw [Nat.pow_succ] at hk hj
    rw [read, read, set]
    by_cases a : k < 2^d <;> by_cases b : j < 2^d
    · rw [if_pos a, if_pos b, if_pos b]
      exact ih _ a b
    · rw [if_pos a, if_neg b, if_neg b, if_neg (show j ≠ k by omega)]
      rfl
    · rw [if_neg a, if_pos b, if_pos b, if_neg (show j ≠ k by omega)]
      rfl
    · rw [if_neg a, if_neg b, if_neg b]
      dsimp only [right]
      rw [ih _ (by omega) (by omega)]
      simp only [show j-2^d = k-2^d ↔ j=k by omega]

end Slots

def Tracks (p : Params) (s : Slots τ) (xs : Pool τ.T) : Prop :=
  ∀ k, k < p.n → ∀ i, s.read p.w k = some i ↔ i ∈ xs ∧ i.key = k

variable {p : Params} {s : Slots τ} {xs : Pool τ.T} {i : Job τ.T} {k : Nat}

theorem Tracks.nil (p : Params) : Tracks p (.nil : Slots τ) [] := by
  intro k _ i
  simp [Slots.nil_read]

theorem Tracks.put (h : Tracks p s xs) (a : Legal p.n xs (.put i)) :
    Tracks p (s.set (some i) p.w i.key) (i :: xs) := by
  intro k bound j
  rw [Slots.read_set _ _ (Nat.lt_of_lt_of_le a.1 p.fits)
    (Nat.lt_of_lt_of_le bound p.fits), List.mem_cons]
  split
  next eq =>
    subst k
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨.inl rfl, rfl⟩
    · rintro ⟨rfl | mem, key⟩
      · rfl
      · exact False.elim (a.2.1 (List.mem_map.mpr ⟨j, mem, key⟩))
  next ne =>
    rw [h k bound]
    constructor
    · exact fun r => ⟨.inr r.1, r.2⟩
    · rintro ⟨rfl | mem, key⟩
      · exact False.elim (ne key.symm)
      · exact ⟨mem, key⟩

theorem Tracks.del (h : Tracks p s xs) (bound : k < p.n) :
    Tracks p (s.set none p.w k) (without xs k) := by
  intro j hj i
  rw [Slots.read_set _ _ (Nat.lt_of_lt_of_le bound p.fits) (Nat.lt_of_lt_of_le hj p.fits)]
  split
  next eq => simp [without, eq]
  next ne =>
    rw [h j hj]
    simp only [without, List.mem_filter, bne_iff_ne]
    constructor
    · rintro ⟨mem, key⟩
      exact ⟨⟨mem, by omega⟩, key⟩
    · exact fun r => ⟨r.1.1, r.2⟩

theorem Tracks.get (h : Tracks p s xs) (v : Valid p.n xs) (m : i ∈ xs) :
    s.read p.w i.key = some i := (h _ (v.2.2 i m) _).mpr ⟨m,rfl⟩

def original (d : Nat) (s : Slots τ) (j : Job) : Option (Job τ.T) := s.read d j.key

theorem Tracks.restore (h : Tracks p s xs) (v : Valid p.n xs)
    (t : Tree τ) (d : Nat) :
    (encode t d xs).filterMap (original p.w s) = xs := by
  have eq : ∀ j ∈ xs, original p.w s (label t d j) = some j := by
    intro j m
    simp [original, h.get v m]
  clear h v
  unfold encode
  induction xs with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, List.filterMap_cons, eq j (List.mem_cons_self ..)]
    simp only [ih (fun i m => eq i (List.mem_cons_of_mem j m))]

end Interval.OrderedKeys
