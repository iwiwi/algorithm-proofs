module
public import Two.Listing.Rope

@[expose] public section
namespace Two.Label.Shelf

/-- Only a nonempty child contributes pages. The empty auxiliary
tree is one empty page even if the address range has a large height. -/
def bundle (a b : Shelf) (l r : Rope) :=
  if a.count=0 then r else if b.count=0 then l else Rope.join l r

def packed : Shelf → Rope
  | tray l => Rope.page l
  | fork a b => bundle a b a.packed b.packed

theorem packed_level (s : Shelf) : s.packed.Level := by
  induction s with
  | tray => trivial
  | fork a b h v =>
    rw [packed,bundle]
    split
    · exact v
    split
    · exact h
    exact (Rope.joined h v).1

variable {s a b : Shelf}

theorem packed_items (s : Shelf) : s.packed.items=s.items := by
  induction s with
  | tray => rfl
  | fork a b h v =>
    rw [items,packed,bundle]
    split
    next e => rw [v,List.length_eq_zero_iff.mp e,List.nil_append]
    split
    next e => rw [h,List.length_eq_zero_iff.mp e,List.append_nil]
    rw [(Rope.joined a.packed_level b.packed_level).2.1,h,v]

theorem packed_empty (h : s.count=0) : s.packed=Rope.page [] := by
  induction s with
  | tray l => rw [packed,List.length_eq_zero_iff.mp (show l.length = 0 from h)]
  | fork a b i j =>
    rw [fork_count] at h
    rw [packed,bundle,ite_eq_left (show a.count=0 by omega),j (by omega)]

theorem packed_up (a b : Shelf) : (fork a b).packed.rank ≤ max a.packed.rank b.packed.rank+1 := by
  rw [packed,bundle]
  split
  · omega
  split
  · omega
  exact (Rope.joined a.packed_level b.packed_level).2.2

theorem Good.packed_rank (v : s.Good) : s.packed.rank ≤ s.height := by
  induction s with
  | tray => exact Nat.zero_le _
  | fork a b x y =>
    rw [Good] at v
    rw [height]
    exact Nat.le_trans (packed_up _ _) (Nat.succ_le_succ
      (Nat.max_le.mpr ⟨x v.1, by rw [v.2.2.1]; exact y v.2.1⟩))

theorem pack_balance (h : Nat) (l : List Ticket) : (balance h l).packed.rank ≤ h := by
  induction h generalizing l with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    simp only [balance]
    exact Nat.le_trans (packed_up _ _) (Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _,ih _⟩))

theorem Good.packed_dense (v : s.Good) (p : s.count ≠ 0) : s.packed.Dense := by
  induction s with
  | tray l =>
    rw [Good] at v
    exact ⟨Nat.pos_of_ne_zero p,v.1,v.2.2⟩
  | fork a b x y =>
    rw [Good] at v
    rw [fork_count] at p
    rw [packed,bundle]
    split
    · exact y v.2.1 (by omega)
    split
    · exact x v.1 (by omega)
    exact (Rope.joined (x v.1 (by omega)) (y v.2.1 (by omega))).1

end Two.Label.Shelf
