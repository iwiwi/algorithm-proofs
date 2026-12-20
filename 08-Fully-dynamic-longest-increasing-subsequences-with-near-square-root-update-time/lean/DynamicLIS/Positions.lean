module

public import DynamicLIS.Chain

@[expose] public section

/-! Global ranks and growth under edits. A primitive uses 'some x' for
    insertion and 'none' for deletion. A substitution is their composition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def removed (o : Option α) : Nat := if o.isSome then 0 else 1
def added (o : Option α) : Nat := if o.isSome then 1 else 0

def fire (o : Option α) (i : Nat) (w : List α) : List α :=
  w.take i ++ o.toList ++ w.drop (i + removed o)

theorem fire_here {o : Option α} {i : Nat} {w : List α}
    (hi : i + removed o ≤ w.length) (v : List α) :
    fire o i (w ++ v) = fire o i w ++ v := by
  have h : i ≤ w.length := by omega
  simp only [fire,List.take_append_of_le_length h,List.drop_append_of_le_length hi,List.append_assoc]

theorem fire_later {o : Option α} {i : Nat} {w : List α}
    (hi : ¬i + removed o ≤ w.length) (v : List α) :
    fire o i (w ++ v) = w ++ fire o (i-w.length) v := by
  have hr : removed o ≤ 1 := by cases o <;> simp [removed]
  have h : w.length ≤ i := by omega
  have h' : w.length ≤ i + removed o := by omega
  have he : i + removed o - w.length = i - w.length + removed o := by omega
  simp only [fire,List.take_append,List.drop_append,List.take_of_length_le h,
    List.drop_eq_nil_of_le h',List.nil_append,List.append_assoc,he]

theorem fire_growth (o : Option α) (i : Nat) (w : List α) :
    (fire o i w).length ≤ w.length + added o := by
  cases o <;> simp [fire,removed,added] <;> omega

theorem fire_delete_len {i : Nat} {w : List α} (hi : i < w.length) :
    (fire none i w).length + 1 = w.length := by
  simp [fire,removed]
  omega

theorem fire_substitute {i : Nat} {w : List α} (hi : i < w.length) (x : α) :
    fire (some x) i (fire none i w) = (Edit.substitute i x).apply w := by
  have he : (w.take i).length = i := by simp; omega
  have ht : (w.take i ++ w.drop (i+1)).take i = w.take i := by
    rw [List.take_append]
    simp [he,List.take_take]
  have hd : (w.take i ++ w.drop (i+1)).drop i = w.drop (i+1) := by
    rw [List.drop_append]
    simp [he]
  simp [fire,removed,Edit.apply,ht,hd]

def Small (m : Nat) (a : List (Block α)) : Prop := ∀ b ∈ a, b.word.length ≤ m

theorem Small.nil (m : Nat) : Small m ([] : List (Block α)) := by simp [Small]

theorem Small.cons {m : Nat} {b : Block α} {a : List (Block α)}
    (h : Small m a) (hb : b.word.length ≤ m) : Small m (b::a) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hb
  · exact h z hz

theorem Small.append {m : Nat} {a b : List (Block α)} (ha : Small m a)
    (hb : Small m b) : Small m (a ++ b) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (ha z) (hb z)

theorem Small.sub {m : Nat} {a b : List (Block α)} (ha : Small m a)
    (hb : b ⊆ a) : Small m b := fun _ hz => ha _ (hb hz)

theorem Small.mono {m n : Nat} {a : List (Block α)} (ha : Small m a)
    (hb : m ≤ n) : Small n a := fun _ hz => Nat.le_trans (ha _ hz) hb

theorem small_map {m : Nat} {a b : List (Block α)}
    (he : a.map Block.word = b.map Block.word) (ha : Small m a) : Small m b := by
  intro x hx
  have hm := List.mem_map_of_mem (f := Block.word) hx
  rw [← he] at hm
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
  rw [← he]
  exact ha _ hy

/-- At most d growth on every suffix. All earlier slot capacity bounds
    also increase by at most d. -/
structure Growth (a b : List (Block α)) (d : Nat) : Prop where
  slots : b.length = a.length
  mass : ∀ j, (word (b.drop j)).length ≤ (word (a.drop j)).length + d
  limit : ∀ j m, Small m (a.take j) → Small (m+d) (b.take j)

theorem Growth.total {a b : List (Block α)} {d : Nat} (g : Growth a b d) :
    (word b).length ≤ (word a).length + d := by simpa using g.mass 0

theorem Growth.small {a b : List (Block α)} {d m : Nat} (g : Growth a b d)
    (ha : Small m a) : Small (m+d) b := by
  have hs := g.limit b.length m (ha.sub (List.take_sublist _ _).subset)
  rwa [List.take_length] at hs

theorem Growth.trans {a b c : List (Block α)} {d f : Nat} (h : Growth a b d)
    (g : Growth b c f) : Growth a c (d+f) := by
  refine ⟨g.slots.trans h.slots,fun j => ?_,fun j m ht => ?_⟩
  · have := h.mass j
    have := g.mass j
    omega
  · rw [←Nat.add_assoc]
    exact g.limit _ _ (h.limit _ _ ht)

theorem Growth.mono {a b : List (Block α)} {d f : Nat} (h : Growth a b d)
    (g : d ≤ f) : Growth a b f := by
  exact ⟨h.slots,fun j => Nat.le_trans (h.mass j) (Nat.add_le_add_left g _),
    fun j m ht => (h.limit j m ht).mono (Nat.add_le_add_left g _)⟩

theorem Growth.skip {a b : List (Block α)} {d : Nat} (h : Growth a b d)
    (x : Block α) : Growth (x::a) (x::b) d := by
  constructor
  · exact congrArg Nat.succ h.slots
  · intro j
    cases j with
    | zero =>
      have := h.total
      simp only [List.drop_zero,word_cons,List.length_append]
      omega
    | succ j => exact h.mass j
  · intro j m ht
    cases j with
    | zero => exact Small.nil _
    | succ j =>
      simp only [List.take_succ_cons] at ht ⊢
      exact (h.limit _ _ (ht.sub (List.sublist_cons_self _ _).subset)).cons
        (Nat.le_trans (ht _ (by simp)) (Nat.le_add_right _ _))

theorem Growth.hit {a b : List (Block α)} {d : Nat} {x y : Block α}
    (h : b.map Block.word = a.map Block.word) (hx : y.word.length ≤ x.word.length + d) :
    Growth (x::a) (y::b) d := by
  constructor
  · have he := congrArg List.length h
    simpa only [List.length_map,List.length_cons,Nat.succ.injEq] using he
  · intro j
    cases j with
    | zero =>
      simp only [List.drop_zero,word_cons,List.length_append,word_eq h]
      omega
    | succ j =>
      have he : (b.drop j).map Block.word = (a.drop j).map Block.word := by
        simp only [List.map_drop,h]
      simp only [List.drop_succ_cons,word_eq he]
      omega
  · intro j m ht
    cases j with
    | zero => exact Small.nil _
    | succ j =>
      simp only [List.take_succ_cons] at ht ⊢
      have hm := ht x (by simp)
      have he : (a.take j).map Block.word = (b.take j).map Block.word := by
        simp only [List.map_take,h]
      exact (small_map he ((ht.sub (List.sublist_cons_self _ _).subset).mono
        (Nat.le_add_right _ d))).cons (by omega)

end DynamicLIS
