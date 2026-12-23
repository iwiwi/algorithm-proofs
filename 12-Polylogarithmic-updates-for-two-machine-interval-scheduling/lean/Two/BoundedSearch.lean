module
public import Two.Memory

@[expose] public section
namespace Two.RAM

open Machine Trie

variable {t : Trie Value} {f : Int → Cell} {v : Cell} {d : Bool} {x l r : Int}

theorem allow (d : Bool) (l r x : Int) :
    (Ahead d (key (if d then r else l)) (key x) ∧
      Ahead d (key x) (key (if d then l else r))) ↔ l ≤ x ∧ x ≤ r := by
  rw [key_order,key_order]
  cases d <;> simp <;> omega

theorem in_range (s : Seek f d l r v) (n : l ≤ x) (m : x ≤ r) (used : f x ≠ .nil)
    (extr : ∀ y, l ≤ y → y ≤ r → f y ≠ .nil → Ahead d (key x) (key y)) :
    v = .num x := by
  rcases s with ⟨_,h⟩|⟨y,rfl,a,b,c,g⟩
  · exact (used (h _ n m)).elim
  have u := (key_order ..).mp (extr y a b c)
  have z := g _ n m used
  congr 1
  cases d <;> simp at u z <;> omega

theorem no_key (s : Seek f d l r v)
    (miss : ∀ i, l ≤ i → i ≤ r → f i ≠ .nil → False) : v = .nil := by
  rcases s with h|⟨i,_,l,r,m,_⟩
  · exact h.1
  · exact (miss i l r m).elim

/-- The two-sided finite search implements the entire relational rule. -/
theorem Represents.seek (h : Represents (.dict t) (.dict f)) (s : Seek f d l r v) :
    Represents (RAM.seek d t l r).1 v := by
  have valid : CleanTree t := by cases h; assumption
  let a := key (if d then r else l)
  let b := key (if d then l else r)
  have lo (n : Int) (ll : l ≤ n) (rr : n ≤ r) : Ahead d a (key n) :=
    ((allow d l r n).mpr ⟨ll,rr⟩).1
  rcases valid.ready.next d a with ⟨eq,no⟩|⟨e,p,eq,above,m,first⟩
  · have u := no_key s (by
      intro i g k z
      obtain ⟨e,x⟩ := (h.found i).mp z
      rw [no _ (lo i g k)] at x
      contradiction)
    unfold a at eq
    simp only [RAM.seek,eq,u]
    exact .nil
  · obtain ⟨rfl,pe,_⟩ := valid.valid p e m
    have use := (h.found e.index).mpr ⟨e,m⟩
    have e1 (i : Int) (ll : l ≤ i) (rr : i ≤ r) (m : f i ≠ .nil) :
        Ahead d (key e.index) (key i) := by
      obtain ⟨j,y⟩ := (h.found _).mp m
      exact first _ _ (lo i ll rr) y
    unfold a at eq above
    simp only [RAM.seek,eq,pe]
    by_cases u : (ordered d (key e.index) b).1 = true
    · unfold b at u
      rw [ite_eq_left u]
      obtain ⟨ll,rr⟩ := (allow d l r e.index).mp ⟨above,u⟩
      rw [in_range s ll rr use e1]
      exact .num _
    · have h' := u
      unfold b at h'
      rw [ite_eq_right h']
      have bad : ¬Ahead d (key e.index) b := u
      unfold b at bad
      rw [key_order] at bad
      have miss := no_key s (by
        intro i ll rr m
        have := (key_order ..).mp (e1 _ ll rr m)
        cases d <;> simp at this bad <;> omega)
      rw [miss]
      exact .nil

end Two.RAM
