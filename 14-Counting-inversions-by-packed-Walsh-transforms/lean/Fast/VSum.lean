module

public import Fast.VBinary

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def low (len : E) : Code := wipe 9 ▷ .repeat 51 len lowBit

def accumulate : Code := .store 1 0 (E.read 1 0 + E.read 9 curr)

def sumCode : Code := .store 1 0 0 ▷ .repeat 40 (.reg 3) accumulate

structure Result (xs : List ℕ) (m : Heap) : Prop where
  scalar : m 1 0=inversions xs
  entries : ∀ i, i < xs.length → m 9 i=atScale xs 1 i

variable {a : Inv.Scale} {m v : Heap} {r : Tape} {i b d : ℕ} {xs ys : List ℕ} {z : E}

theorem low_run (hy : Input a r m ys) (rn : r 3=a.N)
    (len : ∀ v, Eval a.w a.s r v z d) (hd : d ≤ a.K) (ht : z.cost ≤ 10) :
    ∃ v, Run a.w a.s (low z) r m v (40*a.N+320*d*a.N) ∧ v 0=m 0 ∧
      Accounted a (padded ys a.N) (2^d) v := by
  obtain ⟨u,ru,eu,zu⟩ := wipe_run 9 rn m
  let P := fun j v => v 0=m 0 ∧ Accounted a (padded ys a.N) (2^j) v
  have h0 : P 0 u := by
    refine ⟨eu 0 (by decide),?_⟩
    intro i hi
    simp [zu _ hi.le]
  obtain ⟨v,rv,ev,av⟩ := Run.loopState (i:=51) (p:=lowBit) P (310*a.N) (len u) h0
    (fun i hi w e => by
      obtain ⟨v,hv,ev,av⟩ := lowBit_run (hy.keep e.1) rn (hi.trans_le hd) e.2
      exact ⟨v,hv,ev.trans e.1,av⟩)
    (t:=12+2*d+d*(310*a.N)) (by omega)
  refine ⟨v,(ru.seq rv).more ?_,ev,av⟩
  have := a.npos
  have := Nat.le_mul_of_pos_right d a.npos
  rw [Nat.mul_left_comm d 310, mul_assoc 320]
  omega

theorem end_eq (hp : xs.Perm (List.range a.N)) (h : Accounted a xs (2^a.K) m)
    (hi : i < a.N) : m 9 i=atScale xs 1 i := by
  simpa only [show 2^a.K=a.N from rfl,atScale_end hp,add_zero] using h _ hi

theorem sum_run (hp : ys.Perm (List.range ys.length)) (hy : Input a r m ys) (rn : r 3=a.N)
    (h : Accounted a (padded ys a.N) (2^a.K) m) :
    ∃ v, Run a.w a.s sumCode r m v (20*a.N) ∧ Result ys v := by
  let xs := padded ys a.N
  have hs : xs.length=a.N := hy.perm.length_eq.trans List.length_range
  have hn : total a.N (atScale xs 1) = count ys := by
    rw [atScale_sum _ _ hs.ge,List.take_of_length_le hs.le,count_pad hp]
  have hb (i : ℕ) (hi : i ≤ a.N) : total i (atScale xs 1) ≤ a.N*a.N := by
    apply (total_prefix hi).trans
    rw [hn]
    exact (Inv.count_le _).trans (Nat.mul_le_mul hy.enough hy.enough)
  let u := wr m 1 0 0
  have r0 : Run a.w a.s (.store 1 0 0) r m u 3 := .store .zero (Fits.place (Nat.zero_le a.N)) .zero
  let P := fun i (v : Heap) => v 9=m 9 ∧ v 1 0=total i (atScale xs 1)
  have h0 : P 0 u := ⟨by simp +decide [u],by simp [u]⟩
  have en : Eval a.w a.s r u (.reg 3) a.N := .regEq rn (a.small le_rfl)
  obtain ⟨v,rv,ev,av⟩ := Run.loopState (i:=40) (p:=accumulate) P 8 en h0
    (fun i hi w e => by
      have ei : Eval a.w a.s (put r 40 i) w curr i := .regEq put_eq (a.small hi.le)
      have ev := ei.load (b:=9) (Fits.place hi.le)
        (show w 9 i=atScale xs 1 i by rw [e.1]; exact end_eq hy.perm h hi)
        (a.small ((atScale_le xs 1 i).trans hi.le))
      have ez : Eval a.w a.s (put r 40 i) w (.read 1 0) (total i (atScale xs 1)) :=
        .load .zero (Fits.place (Nat.zero_le a.N)) e.2 (answerSmall (hb i hi.le))
      have et := ez.add ev (answerSmall (by rw [← total_succ]; exact hb _ hi))
      exact ⟨_,(Run.store (b:=1) .zero (Fits.place (Nat.zero_le a.N)) et).more (by decide),
        by simp +decide [e.1],by simp [total_succ]⟩)
    (t:=14*a.N) (by change 1+2+2*a.N+a.N*8 ≤ _; have := a.npos; omega)
  refine ⟨_,(r0.seq rv).more (by have := a.npos; omega),?_,?_⟩
  · rw [av,hn,inversion_count]
  intro i hi
  rw [ev,end_eq hy.perm h (hi.trans_le hy.enough),atScale_pad ys _ hi]

end Fast.Vec
