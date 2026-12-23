module

public import Two.Keys

@[expose] public section

namespace Two.Keys

open Machine Cell

/-- A sparse table with a given domain and arbitrary values. -/
def entries (s : Keys) (v : Int → Cell) (x : Int) : Cell :=
  if x ∈ s then pair (v x) .nil else .nil

def table (s : Keys) (v : Int → Cell) : Cell := dict (entries s v)

def index (s : Keys) : Cell := s.table fun _ => .nil

@[simp] theorem empty_table (v : Int → Cell) :
    empty.table v = dict (fun _ => .nil) := by
  unfold table; congr 1

@[simp] theorem nonempty (s : Keys) (v : Int → Cell) (x : Int) :
    s.entries v x ≠ .nil ↔ x ∈ s := by simp [entries]

theorem eq_table {s t : Keys} {u v : Int → Cell}
    (e : ∀ x, x ∈ s ↔ x ∈ t) (h : ∀ x ∈ s, u x = v x) : s.table u = t.table v := by
  unfold table
  congr 1
  funext x
  by_cases a : x ∈ s
  · simp [entries,a,(e _).mp a,h _ a]
  · simp [entries,a,← e]

/-- Extreme search with r+1 denoting absence. -/
def nextList (l r : Int) : List Int → Int
  | [] => r+1
  | x::xs => if l ≤ x ∧ x ≤ r then min x (nextList l r xs) else nextList l r xs

def next (s : Keys) (l r : Int) := nextList l r s.list

structure Next (s : Keys) (l r z : Int) : Prop where
  hit : z = r+1 ∨ (z ∈ s ∧ l ≤ z ∧ z ≤ r)
  le : ∀ x ∈ s, l ≤ x → x ≤ r → z ≤ x

theorem next_spec (s : Keys) (l r : Int) : Next s l r (s.next l r) := by
  have gen : ∀ t,
      (nextList l r t = r+1 ∨ (nextList l r t ∈ t ∧ l ≤ nextList l r t ∧ nextList l r t ≤ r)) ∧
      ∀ x ∈ t, l ≤ x → x ≤ r → nextList l r t ≤ x := by
    intro t
    induction t with
    | nil => simp [nextList]
    | cons x t ih =>
      obtain ⟨u,b⟩ := ih
      rw [nextList]
      split
      · constructor
        · rw [Int.min_def]
          split
          · simp_all
          · rcases u with e|⟨m,ge,le⟩
            · omega
            · exact .inr ⟨.tail _ m,ge,le⟩
        · intro y hy a c
          rcases List.mem_cons.mp hy with e|e
          · omega
          · have := b y e a c
            omega
      · constructor
        · rcases u with e|⟨m,ge,le⟩
          · exact .inl e
          · exact .inr ⟨.tail _ m,ge,le⟩
        · intro y hy a c
          rcases List.mem_cons.mp hy with e|e
          · omega
          · exact b y e a c
  exact ⟨(gen s.list).1,(gen s.list).2⟩

theorem next_found {s : Keys} {l r : Int} (ne : s.next l r ≤ r) :
    s.next l r ∈ s ∧ l ≤ s.next l r := by
  rcases (next_spec s l r).hit with e|e
  · omega
  exact ⟨e.1,e.2.1⟩

theorem next_iff {s : Keys} {l r z : Int} (e : Next s l r z) : s.next l r = z := by
  have sp := next_spec s l r
  rcases e.hit with h|⟨m,a,b⟩ <;> rcases sp.hit with k|⟨n,c,d⟩
  · omega
  · have := e.le _ n c d
    omega
  · have := sp.le _ m a b
    omega
  · exact Int.le_antisymm (sp.le _ m a b) (e.le _ n c d)

/-- First copy of a key at or above t, or t+P when the set is empty. -/
def ceil (s : Keys) (P t : Int) : Int :=
  let u := s.next (t%P) (P-1)
  if u < P then t-t%P+u else t-t%P+P+s.next 0 (t%P-1)

structure Ceiling (P : Int) (s : Keys) (t z : Int) : Prop where
  bounds : t ≤ z ∧ z ≤ t+P
  hit : z < t+P → repeats P s z
  le : ∀ y, repeats P s y → t ≤ y → z ≤ y

theorem ceil_spec {P : Int} (hp : 0 < P) (s : Keys) (t : Int) :
    Ceiling P s t (s.ceil P t) := by
  have lo := Int.emod_nonneg t (by omega : P ≠ 0)
  have hi := Int.emod_lt_of_pos t hp
  let a := s.next (t%P) (P-1)
  let b := s.next 0 (t%P-1)
  have ha : a = P-1+1 ∨ a ∈ s ∧ t%P ≤ a ∧ a ≤ P-1 :=
    (next_spec s _ _).hit
  have hb : b = t%P-1+1 ∨ b ∈ s ∧ 0 ≤ b ∧ b ≤ t%P-1 :=
    (next_spec s _ _).hit
  have hd : P ∣ t-t%P := div_diff.mpr (Int.emod_emod ..).symm
  change Ceiling P s t (if a < P then t-t%P+a else t-t%P+P+b)
  constructor
  · split <;> omega
  · split
    next e =>
      intro _
      unfold repeats
      rw [Int.add_comm, shift_mod _ hd, Int.emod_eq_of_lt (by omega) e]
      exact (ha.resolve_left (by omega)).1
    next e =>
      intro f
      unfold repeats
      rw [Int.add_comm, shift_mod _ (Int.dvd_add hd (Int.dvd_refl P)),
        Int.emod_eq_of_lt (by omega) (by omega)]
      exact (hb.resolve_left (by omega)).1
  · intro y hy ty
    have ylo := Int.emod_nonneg y (by omega : P ≠ 0)
    have yhi := Int.emod_lt_of_pos y hp
    have yd : P ∣ y-y%P := div_diff.mpr (Int.emod_emod ..).symm
    have dif := Int.dvd_sub yd hd
    by_cases e : y-y%P = t-t%P
    · have u : a ≤ y%P := (next_spec s _ _).le _ hy (by omega) (by omega)
      split <;> omega
    · have l : t-t%P < y-y%P := by
        by_cases f : y-y%P < t-t%P
        · have := Int.le_of_dvd (by omega) (Int.dvd_sub hd yd)
          omega
        · omega
      have z := Int.le_of_dvd (by omega) dif
      by_cases f : y%P < t%P
      · have u : b ≤ y%P := (next_spec s _ _).le _ hy ylo (by omega)
        split <;> omega
      · split <;> omega

end Two.Keys
