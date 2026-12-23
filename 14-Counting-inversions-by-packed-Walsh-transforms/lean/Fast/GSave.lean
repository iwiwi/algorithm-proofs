module

public import Fast.GJobs

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def Column (n : ℕ) (m : Heap) (b : Bank) (x : Tape) := ∀ i, i < n → m b (off n+i) = x i
def Count (n : ℕ) (m : Heap) (r : ℕ) := m 4 (off n) = r
def Fixed (n : ℕ) (m v : Heap) (k : ℕ) :=
  ∀ b : Bank, b.val < k → ∀ i, off n ≤ i → v b i = m b i

def save (b : Bank) (e : E) := Code.repeat 1 (.reg 0) (.store b (base+cur) e)

variable {n r k t i : ℕ} {e : E} {b : Bank} {m v u : Heap} {x : Tape}

theorem save_add (b : Bank) (he : e.addShift) : (save b e).addShift :=
  ⟨trivial,⟨room_add,trivial⟩,he⟩

theorem save_run (f : Tape)
    (eval : ∀ i, i < n → ∀ u, Only b m u → Read n (source n i) u e (f i))
    (hc : e.cost ≤ 100) :
    ∃ v, Step n (save b e) (init n) m v (120*(n+1)) ∧
      Column n v b f ∧ Only b m v := by
  obtain ⟨v,hv,hw⟩ := write_vector (b:=b) (d:=off n) (r0:=1) (a:=base+cur) (f:=e)
    (fun i : Fin n => f i) (en (show init n 0=n from rfl)) (fun i u hu _ => by
      have hi := i.isLt.le
      exact ⟨ea (source_zero _ _) (ec (low hi)) hi,room hi,eval _ i.isLt u hu⟩)
    (c:=120*(n+1)) (by
      change 1+2+2*n+n*(7+e.cost+1) ≤ _
      have := Nat.mul_le_mul_left n hc
      rw [Nat.mul_add,Nat.mul_add]; omega)
  exact ⟨v,hv,fun i hi => hw.atIndex ⟨i,hi⟩,hw.only⟩

theorem Fixed.then (h : Fixed n m v k) (g : Fixed n v u k) : Fixed n m u k :=
  fun b hb i hi => (g b hb i hi).trans (h b hb i hi)

theorem Fixed.less (h : Fixed n m v k) (ht : t ≤ k) : Fixed n m v t :=
  fun b hb => h b (hb.trans_le ht)

theorem Fixed.after (h : Saved n m v) (g : Only b v u) (hk : k ≤ b.val) :
    Fixed n m u k := by
  intro c hc i hi
  have ne : c ≠ b := by intro e; subst c; omega
  rw [g c ne]
  exact h c i hi

theorem Column.kept (h : Column n m b x) (g : Fixed n m v k) (hb : b.val < k) :
    Column n v b x :=
  fun i hi => (g b hb _ (Nat.le_add_right _ _)).trans (h i hi)

theorem Count.kept (h : Count n m r) (g : Fixed n m v k) (hk : 4 < k) :
    Count n v r := (g 4 hk _ le_rfl).trans h

theorem Column.read (h : Column n m b x) (hi : i < n) (hb : x i < 2^width n) :
    Read n (source n i) m (high b cur) (x i) :=
  fetch (source_zero _ _) (ec (low hi.le)) hi.le (h i hi) hb

theorem Count.read (h : Count n m r) (hr : r ≤ n) :
    Read n (source n i) m (.read 4 base) r :=
  (es (source_zero _ _)).load (by have := room (n:=n) (i:=0) (by omega); omega)
    h (small (low hr))

/-- Keep the input banks and any earlier corner answers. -/
def Outside (n : ℕ) (m v : Heap) (k : ℕ) :=
  ∀ b : Bank, b.val < k ∨ 10 ≤ b.val → ∀ i, off n ≤ i → v b i = m b i

theorem Outside.fixed (h : Outside n m v k) : Fixed n m v k :=
  fun a ha => h a (.inl ha)

theorem Outside.after (h : Saved n m v) (g : Only b v u) (hk : k ≤ b.val)
    (hb : b.val < 10) : Outside n m u k := by
  intro c hc i hi
  have ne : c ≠ b := by intro e; subst c; omega
  rw [g c ne]
  exact h c i hi

end Fast.Geo
