module

public import Fast.GMeasure

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def lastEntry : E := .read 9 xRank

def first := measure false ▷ save 8 lastEntry
def second (b : Bank) := measure true ▷ save b (high 8 cur - lastEntry)
def difference (b : Bank) := first ▷ second b

theorem diff_add (b : Bank) : (difference b).addShift :=
  ⟨⟨measure_add _,save_add _ x_add⟩,
    measure_add _,save_add _ ⟨high_add (e:=cur) trivial _,x_add⟩⟩

variable {n r i : ℕ} {X Y x y : Tape} {m v u : Heap} {mask s t : Bool} {b : Bank}

theorem lastEntry_eval (h : Ready n r X Y m) (hi : i < n)
    (sv : Saved n m v) (ev : v 9 (X i) = countAt n r mask X Y i)
    (hu : Only b v u) (h6 : b ≠ 6) (h9 : b ≠ 9) :
    Read n (source n i) u lastEntry (countAt n r mask X Y i) := by
  have hx : Column n u 6 X := by
    intro j hj
    rw [hu 6 h6.symm,sv 6 _ (Nat.le_add_right _ _),h.x _ hj]
  have lk := low (h.orderX.range _ hi).le
  exact (hx.read hi (small lk)).load lk ((congrFun (hu 9 h9.symm) _).trans ev)
    (small (low (countAt_le ..)))

theorem first_run (h : Ready n r X Y m) :
    ∃ v, Step n first (init n) m v (fee Vec.onWords*unitTime n) ∧
      Column n v 8 (countAt n r false X Y) ∧ Outside n m v 8 := by
  obtain ⟨w,hw,sw,ew⟩ := measure_run h false
  obtain ⟨z,hz,cz,oz⟩ := save_run (b:=8) _ (fun i hi u hu =>
    lastEntry_eval h hi sw (ew i hi) hu (by decide) (by decide)) (by decide)
  exact ⟨z,(hw.seq hz).more (pays Vec.onWords n),cz,Outside.after sw oz le_rfl (by decide)⟩

def subtracted (n r : ℕ) (X Y : Tape) (i : ℕ) :=
  countAt n r false X Y i - countAt n r true X Y i

theorem second_run (h : Ready n r X Y m) (hb : 10 ≤ b.val)
    (cv : Column n m 8 (countAt n r false X Y)) :
    ∃ v, Step n (second b) (init n) m v (fee Vec.onWords*unitTime n) ∧
      Column n v b (subtracted n r X Y) ∧ Fixed n m v b.val := by
  obtain ⟨w,hw,sw,ew⟩ := measure_run h true
  have eval (i : ℕ) (hi : i < n) (u : Heap) (hu : Only b w u) :
      Read n (source n i) u (high 8 cur - lastEntry) (subtracted n r X Y i) := by
    have fc := Fixed.after sw hu hb
    have ec := (cv.kept fc (by decide)).read hi (small (low (countAt_le ..)))
    have ht := lastEntry_eval h hi sw (ew _ hi) hu
      (fun e => by rw [e] at hb; exact (by decide : ¬ 10 ≤ (6:Bank).val) hb)
      (fun e => by rw [e] at hb; exact (by decide : ¬ 10 ≤ (9:Bank).val) hb)
    exact ec.sub ht
  obtain ⟨z,hz,cz,oz⟩ := save_run _ eval (by decide)
  exact ⟨z,(hw.seq hz).more (pays Vec.onWords n),cz,Fixed.after sw oz le_rfl⟩

def Answers (n r : ℕ) (b : Bank) (f : Tape) (m : Heap) :=
  ∀ j, r ≤ j → j < n → m b (off n+j)=f j

def Preserve (n k : ℕ) (m v : Heap) :=
  ∀ b : Bank, b.val < k → (b.val ≤ 4 ∨ 10 ≤ b.val) → ∀ i, off n ≤ i → v b i=m b i

def sumFee (a b : ℕ) := a+b+1

theorem sum_time (a b n : ℕ) :
    a*unitTime n + b*unitTime n + 1 ≤ sumFee a b*unitTime n := by
  rw [sumFee,add_mul,add_mul,one_mul]; have := covered n; omega

abbrev diffFee := sumFee (fee Vec.onWords) (fee Vec.onWords)

theorem difference_run (h : Ready n r X Y m) (hb : 10 ≤ b.val)
    (hx : Order n r x s X) (hy : Order n r y t Y) :
    ∃ v, Step n (difference b) (init n) m v (diffFee*unitTime n) ∧
      Answers n r b (corner r s t x y) v ∧ Preserve n b.val m v := by
  obtain ⟨w,hw,cw,sw⟩ := first_run h
  obtain ⟨z,hz,cz,sz⟩ := second_run (h.keep sw.fixed le_rfl) hb cw
  have run := (hw.seq hz).more (sum_time (fee Vec.onWords) (fee Vec.onWords) n)
  refine ⟨z,run,?_,?_⟩
  · intro i hi hl
    exact (cz i hl).trans (recover hx hy hi hl)
  intro a ha he i hi
  rw [sz a ha i hi]
  exact sw a (he.imp_left (fun h => h.trans_lt (by decide))) i hi

end Fast.Geo
