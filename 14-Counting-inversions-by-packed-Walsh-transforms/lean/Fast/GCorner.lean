module

public import Fast.GRecover

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def solve (x y dest : Bank) (s t : Bool) :=
  sort x 6 s ▷ sort y 7 t ▷ difference dest
abbrev solveFee := sumFee (fee ranking) (sumFee (fee ranking) diffFee)

theorem solve_add (x y dest : Bank) (s t : Bool) : (solve x y dest s t).addShift :=
  ⟨sort_add _ _ _,sort_add _ _ _,diff_add _⟩

structure Data (n r : ℕ) (cols : Bank → Tape) (m : Heap) : Prop where
  points : Count n m r
  le : r ≤ n
  values : ∀ b : Bank, b.val < 4 → Column n m b (cols b)
  valid : ∀ b : Bank, b.val < 4 → Bounded n (cols b)

variable {n r k i : ℕ} {m v : Heap} {cols : Bank → Tape} {f : Tape} {x y b : Bank}

theorem Data.keep (h : Data n r cols m) (hp : Preserve n k m v) (hl : 5 ≤ k) :
    Data n r cols v := by
  have he : Fixed n m v 5 :=
    fun c hc => hp c (hc.trans_le hl) (.inl (by omega))
  exact ⟨h.points.kept he (by decide),h.le,
    fun c hc => (h.values c hc).kept he (by omega),h.valid⟩

theorem Answers.keep (h : Answers n r b f m) (hp : Preserve n k m v)
    (hb : 10 ≤ b.val) (hk : b.val < k) : Answers n r b f v :=
  fun i hi hl => (hp b hk (.inr hb) _ (Nat.le_add_right _ _)).trans (h i hi hl)

theorem solve_run (h : Data n r cols m) (hx : x.val < 4) (hy : y.val < 4)
    (hb : 10 ≤ b.val) (s t : Bool) :
    ∃ v, Step n (solve x y b s t) (init n) m v (solveFee*unitTime n) ∧
      Answers n r b (corner r s t (cols x) (cols y)) v ∧ Preserve n b.val m v := by
  obtain ⟨u,X,hu,hX,cX,su⟩ := sort_run x 6 s (h.values _ hx) (h.valid _ hx)
    r (by decide) (by decide)
  have iy := (h.values _ hy).kept su.fixed (hy.trans (by decide))
  obtain ⟨w,Y,hw,hY,cY,sw⟩ := sort_run y 7 t iy (h.valid _ hy) r (by decide) (by decide)
  have ready : Ready n r X Y w :=
    ⟨(h.points.kept su.fixed (by decide)).kept sw.fixed (by decide),h.le,
      cX.kept sw.fixed (by decide),cY,hX.toListing,hY.toListing⟩
  obtain ⟨z,hz,az,pz⟩ := difference_run ready hb hX hY
  have e := (hw.seq hz).more (sum_time (fee ranking) diffFee n)
  have g := (hu.seq e).more (sum_time (fee ranking) (sumFee (fee ranking) diffFee) n)
  refine ⟨z,g,az,?_⟩
  intro c hc he j hj
  exact (pz c hc he _ hj).trans ((sw c (he.imp_left (fun l => l.trans_lt (by decide))) _ hj).trans
    (su c (he.imp_left (fun l => l.trans_lt (by decide))) _ hj))

end Fast.Geo
