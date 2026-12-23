module

public import Two.Circle

@[expose] public section

namespace Two

/-- Finite sets written in increasing order, used to specify sparse tables. -/
structure Keys where
  list : List Int
  sorted : list.Pairwise (· < ·)

namespace Keys

instance : Membership Int Keys where mem s x := x ∈ s.list

instance (x : Int) (s : Keys) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (x ∈ s.list))

def size (s : Keys) := s.list.length

def empty : Keys := ⟨[],.nil⟩

def one (z : Int) : Keys := ⟨[z],by simp⟩

theorem nodup (s : Keys) : s.list.Nodup :=
  s.sorted.imp (fun _ => by omega)

theorem unique {l r : List Int} (a : l.Pairwise (· < ·)) (b : r.Pairwise (· < ·))
    (h : ∀ z, z ∈ l ↔ z ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r => have := h y; simp at this
  | cons x l ih =>
    cases r with
    | nil => have := h x; simp at this
    | cons y r =>
      obtain ⟨left,rest⟩ := List.pairwise_cons.mp a
      obtain ⟨right,last⟩ := List.pairwise_cons.mp b
      have e : x = y := by
        have u := (h x).mp (.head _)
        have v := (h y).mpr (.head _)
        rcases List.mem_cons.mp u with e|u
        · exact e
        rcases List.mem_cons.mp v with e|v
        · exact e.symm
        have := left y v
        have := right x u
        omega
      subst y
      congr 1
      apply ih rest last
      intro z
      by_cases e : z = x
      · subst z
        exact iff_of_false (fun e => (Int.lt_irrefl _) (left _ e))
          (fun e => (Int.lt_irrefl _) (right _ e))
      · simpa [e] using h z

@[ext] theorem ext {s t : Keys} (e : ∀ z, z ∈ s ↔ z ∈ t) : s = t := by
  cases s; cases t
  congr 1
  exact unique (by assumption) (by assumption) e

def insert (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x < y then x::y::ys else if x = y then y::ys else y::insert x ys

theorem mem_insert (z x : Int) (l : List Int) : z ∈ insert x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insert]
  | cons y l ih =>
    rw [insert]
    split
    · simp
    split
    next e => simp [e]
    · simp [ih,or_left_comm]

theorem sorted_insert (x : Int) {l : List Int} (h : l.Pairwise (· < ·)) :
    (insert x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insert]
  | cons y l ih =>
    obtain ⟨left,rest⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with e|e
      · omega
      · have := left z e
        omega
    split
    · exact h
    refine List.pairwise_cons.mpr ⟨?_,ih rest⟩
    intro z hz
    rcases (mem_insert z x _).mp hz with e|e
    · omega
    · exact left z e

def add (s : Keys) (x : Int) : Keys := ⟨insert x s.list, sorted_insert x s.sorted⟩

def ofList : List Int → Keys
  | [] => empty
  | x::l => (ofList l).add x

def union (s t : Keys) := ofList (s.list++t.list)
def image (s : Keys) (f : Int → Int) := ofList (s.list.map f)
def diff (s t : Keys) : Keys :=
  ⟨s.list.filter (fun x => decide (x ∉ t)), s.sorted.sublist List.filter_sublist⟩

@[simp] theorem mem_list (s : Keys) (x : Int) : x ∈ s.list ↔ x ∈ s := Iff.rfl
@[simp] theorem not_mem (x : Int) : x ∉ empty := List.not_mem_nil
@[simp] theorem mem_one (x y : Int) : x ∈ one y ↔ x = y := List.mem_singleton
@[simp] theorem mem_add (s : Keys) (x y : Int) : x ∈ s.add y ↔ x=y ∨ x ∈ s :=
  mem_insert _ _ _

@[simp] theorem mem_of (x : Int) (l : List Int) : x ∈ ofList l ↔ x ∈ l := by
  induction l <;> simp [ofList, *]

@[simp] theorem mem_union (s t : Keys) (x : Int) :
    x ∈ s.union t ↔ x ∈ s ∨ x ∈ t := by simp [union]

@[simp] theorem mem_diff (s t : Keys) (x : Int) :
    x ∈ s.diff t ↔ x ∈ s ∧ x ∉ t := by
  change x ∈ s.list.filter _ ↔ _
  simp

@[simp] theorem mem_image (s : Keys) (f : Int → Int) (x : Int) :
    x ∈ s.image f ↔ ∃ z, z ∈ s ∧ f z = x := by simp [image]

theorem card_cover {s : Keys} {l : List Int} (e : ∀ x ∈ s, x ∈ l) :
    s.size ≤ l.length := s.nodup.length_le_of_subset (fun {x} h => e x h)

theorem card_list (l : List Int) : (ofList l).size ≤ l.length :=
  card_cover (by simp)

theorem card_image (s : Keys) (f : Int → Int) : (s.image f).size ≤ s.size := by
  simpa [size,image] using card_list (s.list.map f)

theorem card_union (s t : Keys) : (s.union t).size ≤ s.size + t.size := by
  simpa [size,union] using card_list (s.list++t.list)

theorem card_mono {s t : Keys} (h : ∀ x ∈ s, x ∈ t) : s.size ≤ t.size :=
  card_cover h

theorem card_split (s t : Keys) :
    (s.diff t).size + t.size = s.size + (t.diff s).size := by
  have h1 : ((s.diff t).list ++ t.list).Nodup := by
    refine List.nodup_append.mpr ⟨nodup _, nodup _, ?_⟩
    intro x hx y hy e
    subst y
    exact ((mem_diff ..).mp hx).2 hy
  have h2 : (s.list ++ (t.diff s).list).Nodup := by
    refine List.nodup_append.mpr ⟨nodup _, nodup _, ?_⟩
    intro x hx y hy e
    subst y
    exact ((mem_diff ..).mp hy).2 hx
  have h3 : ∀ x, x ∈ (s.diff t).list ++ t.list ↔ x ∈ s.list ++ (t.diff s).list := by
    intro x; simp; grind
  have eq := Nat.le_antisymm
    (h1.length_le_of_subset (fun {x} e => (h3 x).mp e))
    (h2.length_le_of_subset (fun {x} e => (h3 x).mpr e))
  simpa [size] using eq

def Inside (P : Int) (s : Keys) := ∀ z ∈ s, 0 ≤ z ∧ z < P

def repeats (P : Int) (s : Keys) (x : Int) := x%P ∈ s

theorem repeats_per (P : Int) (s : Keys) : Periodic P (repeats P s) := by
  intro x hx d hd
  unfold repeats
  rw [shift_mod x hd]
  exact hx

def transmit (P : Int) (f : Int → Int) (s : Keys) := s.image (fun x => f x % P)

theorem transmit_inside {P : Int} (h : 0 < P) (f : Int → Int) (s : Keys) :
    Inside P (transmit P f s) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := (mem_image ..).mp hx
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

theorem transmit_eq {P : Int} {f : Int → Int} {s : Keys} (hs : Inside P s)
    (c : Circle P f) : repeats P (transmit P f s) = sent f (repeats P s) := by
  funext z
  apply propext
  constructor
  · intro hz
    obtain ⟨x,hx,e⟩ := (mem_image ..).mp hz
    have b := hs x hx
    exact ⟨_, repeats_per P s x (by
      unfold repeats; rw [Int.emod_eq_of_lt b.1 b.2]; exact hx) _
      (div_diff.mpr e.symm), c.align e⟩
  · rintro ⟨x,hx,rfl⟩
    exact (mem_image ..).mpr ⟨x%P,hx,c.congr (Int.emod_emod ..)⟩

end Keys
end Two
