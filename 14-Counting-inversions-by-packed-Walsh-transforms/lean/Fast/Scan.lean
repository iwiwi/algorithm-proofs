module

public import Fast.Digit

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def scanCode : Code := .store 6 0 0 ▷ .repeat 32 (.reg 26) digitCode

structure Scanned (q : Modulus) (m v : Heap) (base c k b : ℕ) (xs ys : List ℕ) (j : ℕ) : Prop where
  safe : Safe q m v base c k
  buffer : v 5=m 5
  acc : v 6 0=(prior b xs j).length
  ans : v 1 0=m 1 0+total j (between b xs ys)
  done : ∀ i, i < j → Child q v base c i (bucket (xs++ys) b i)
  left : ∀ i, j ≤ i → i < k → Child q v base c i (bucket xs b i)

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j b : ℕ} {xs ys : List ℕ}

theorem Scanned.next (g : Job a q base c k b xs ys) (e : Scanned q m u base c k b xs ys j)
    (p : Progress q u v base c k b j xs ys) (hj : j < k) :
    Scanned q m v base c k b xs ys (j+1) := by
  refine ⟨e.safe.trans p.safe,p.buffer.trans e.buffer,p.sum,?_,?_,?_⟩
  · rw [p.ans,e.ans,total_succ,add_assoc]
  · intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | he
    · exact p.here
    exact p.there i (by omega) _ (g.fit i (by omega)) (e.done i he)
  intro i hi hk
  exact p.there i (by omega) _ (g.prev hk) (e.left i (by omega) hk)

theorem scan_run (h : Fits a q) (f : Setup a q r) (t : Loaded q m)
    (g : Job a q base c k b xs ys) (args : ScanArgs q base c k b xs ys r)
    (buf : Buffer q m (prior b ys q.s)) (hc : Children q m base c k b xs)
    (ha : m 1 0+total k (between b xs ys) ≤ a.N*a.N) :
    ∃ v, Run a.w a.s scanCode r m v (620*q.s) ∧ Safe q m v base c k ∧
      Children q v base c k b (xs++ys) ∧ v 1 0=m 1 0+total k (between b xs ys) := by
  let m₀ := wr m 6 0 0
  have h0 : Run a.w a.s (.store 6 0 0) r m m₀ 3 := .store .zero h.room.space .zero
  have hs : Scanned q m m₀ base c k b xs ys 0 :=
    ⟨Safe.ofOnly _ _ _ t (Only.wrote _ _ _ _) (by decide) (by decide) (by decide) (by decide),
      wr_other (by decide),by simp [m₀,prior,route],by simp +decide [m₀],by simp,
      fun i _ hi => (hc i hi).keep (wr_other (by decide)) (wr_other (by decide))⟩
  have ek : Eval a.w a.s r m₀ (.reg 26) k := .regEq args.digits (a.small g.zone.kn)
  have ht := expense_sum q.Bp b ys k
  rw [g.length,Slice.M,Nat.mul_div_cancel _ q.Bp] at ht
  obtain ⟨v,hv,ev⟩ := Run.loopVary (p:=digitCode) (i:=32) (t:=610*q.s)
    (fun j u => Scanned q m u base c k b xs ys j) (expense q.B b ys) ek hs
    (fun j hj u eu => by
      have hh : u 1 0 + between b xs ys j ≤ a.N*a.N := by
        rw [eu.ans,add_assoc,← total_succ]
        exact (Nat.add_le_add_left (total_prefix hj) _).trans ha
      obtain ⟨v,hv,ev⟩ := digit_run h f eu.safe.ready g args (buf.keep eu.buffer) hj
        (eu.left j (le_refl _) hj) eu.acc hh
      exact ⟨_,hv,eu.next g ev hj⟩)
    (by simp only [E.cost]; have := q.sp; have := g.small; omega)
  exact ⟨v,(h0.seq hv).more (by have := q.sp; omega),ev.safe,ev.done,ev.ans⟩

end Fast.Tab
