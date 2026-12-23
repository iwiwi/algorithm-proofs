module

public import Fast.GPairs

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

structure Ready (n r : ℕ) (X Y : Tape) (m : Heap) : Prop where
  reds : Count n m r
  le : r ≤ n
  x : Column n m 6 X
  y : Column n m 7 Y
  orderX : Listing n X
  orderY : Listing n Y

def xRank := high 6 cur
def yRank := high 7 cur
def emit : Code := .store 0 xRank (E.reg 0 - yRank)
def populate (mask : Bool) :=
  if mask then Code.branch (less cur (.read 4 base)) (.store 0 xRank 0) emit else emit

def measure (mask : Bool) := call (populate mask) (Shift.restricted Vec.onWords)

theorem x_add : xRank.addShift := high_add (e:=cur) trivial 6
theorem y_add : yRank.addShift := high_add (e:=cur) trivial 7
theorem emit_add : emit.addShift := ⟨x_add,trivial,y_add⟩
theorem measure_add (mask : Bool) : (measure mask).addShift := by
  apply call_add _ (Shift.program_addShift _)
  cases mask
  · exact emit_add
  exact ⟨⟨trivial,room_add⟩,⟨x_add,trivial⟩,emit_add⟩

variable {n r i d : ℕ} {X Y a : Tape} {m v : Heap} {mask : Bool}

theorem Ready.keep (h : Ready n r X Y m) (hv : Fixed n m v d) (hd : 8 ≤ d) :
    Ready n r X Y v :=
  ⟨h.reds.kept hv (by omega),h.le,h.x.kept hv (by exact lt_of_lt_of_le (by decide) hd),
    h.y.kept hv (by exact lt_of_lt_of_le (by decide) hd),h.orderX,h.orderY⟩

theorem Ready.xEval (h : Ready n r X Y m) (hi : i < n) :
    Read n (source n i) m xRank (X i) :=
  h.x.read hi (small (low (h.orderX.range i hi).le))

theorem Ready.yEval (h : Ready n r X Y m) (hi : i < n) :
    Read n (source n i) m yRank (Y i) :=
  h.y.read hi (small (low (h.orderY.range i hi).le))

theorem Ready.setup (h : Ready n r X Y m) (ha : ∀ i, i < n → a (X i) = key n r mask Y i) :
    Setup n m (populate mask) X a := by
  intro i hi v hv
  have g := h.keep (d:=8) (fun b _ => hv b) le_rfl
  have ek := (en (source_zero _ _)).sub (g.yEval hi)
  have hl := low (h.orderX.range _ hi).le
  have step : Step n emit (source n i) v (wr v 0 (X i) (n-Y i)) 25 :=
    (Run.store (g.xEval hi) hl ek).more (by decide)
  rw [ha i hi]
  cases mask
  · exact step.more (by decide)
  have ei : Read n (source n i) v cur i := ec (low hi.le)
  have er := g.reds.read (i:=i) g.le
  by_cases hr : i < r
  · rw [key,ite_eq_left (And.intro rfl hr)]
    exact (Run.yes (q:=emit) (ei.lt er hr) (by decide)
      (Run.store (g.xEval hi) hl Eval.zero)).more (by decide)
  rw [key,ite_eq_right (by simp [hr])]
  exact (Run.no (p:=.store 0 xRank 0) (ei.ge er (Nat.le_of_not_gt hr)) step).more (by decide)

theorem measure_run (h : Ready n r X Y m) (mask : Bool) :
    ∃ v, Step n (measure mask) (init n) m v (33000*(n+1)+charge n Vec.onWords) ∧
      Saved n m v ∧ ∀ i, i < n → v 9 (X i) = countAt n r mask X Y i := by
  obtain ⟨a,ha,ea⟩ := values h.orderX Y r mask
  obtain ⟨z,hz,ez⟩ := vector_job ha
  obtain ⟨u,hu,eu,su⟩ := call_run (h.setup ea) h.orderX hz
  refine ⟨u,hu,su,?_⟩
  intro i hi
  have hl := h.orderX.range _ hi
  rw [eu 9 _ (local_lt hl.le),ez _ hl,to_count h.orderX ea hi]

end Fast.Geo
