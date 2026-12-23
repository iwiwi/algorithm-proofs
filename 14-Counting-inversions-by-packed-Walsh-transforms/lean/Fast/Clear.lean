module

public import Fast.Load

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def atBase : E := E.reg 28+4*(E.reg 32*E.reg 31)
def eraseOne : Code := .store 2 (.reg 32) 0 ▷ .store 3 atBase 0
def clear : Code := .repeat 32 (.reg 26) eraseOne

structure Empty (q : Modulus) (m v : Heap) (base c k j : ℕ) : Prop where
  safe : Safe q m v base c k
  ans : v 1=m 1
  zero : ∀ i, i < j → v 2 i=0 ∧ v 3 (loc base c i)=0

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k j b : ℕ}

theorem clear_step (z : Zone a base c k) (rb : r 28=base) (rc : r 31=c)
    (e : Empty q m v base c k j) (hj : j < k) :
    ∃ u, Run a.w a.s eraseOne (put r 32 j) v u 20 ∧ Empty q m u base c k (j+1) := by
  let r' := put r 32 j
  let w := wr v 2 j 0
  let u := wr w 3 (loc base c j) 0
  have hn := hj.le.trans z.kn
  have ei (v : Heap) : Eval a.w a.s r' v (.reg 32) j := .regEq put_eq (a.small hn)
  have eb : Eval a.w a.s r' w (.reg 28) base :=
    .regEq (by simp +decide [r',rb]) (a.linear (by have := z.endAt; omega))
  have ec : Eval a.w a.s r' w (.reg 31) c :=
    .regEq (by simp +decide [r',rc]) (a.small z.cn)
  have ed := z.eval hj eb ec (ei w)
  have hs : loc base c j < a.s := by have := z.room hj; omega
  have eu : Safe q v u base c k := by
    refine ⟨(e.safe.ready.written (b:=2) (by decide)).written (by decide),
      by simp +decide [u,w],by simp +decide [u,w],?_⟩
    intro i hi
    have hh := z.inner hj (Nat.zero_le c)
    have hd : base ≤ loc base c j := Nat.le_add_right _ _
    have ne : i≠loc base c j := by omega
    simp +decide [u,w,ne]
  refine ⟨u,((Run.store (ei v) (Fits.place hn) .zero).seq (.store ed hs .zero)).more
    (by decide),e.safe.trans eu,by simp +decide [u,w,e.ans],?_⟩
  intro i hi
  by_cases he : i=j
  · simp +decide [u,w,he]
  have hl := loc_mono base c (show i < j by omega)
  rw [loc_next] at hl
  have ne : loc base c i ≠ loc base c j := by have := z.cp; omega
  have hz := e.zero i (by omega)
  simp +decide [u,w,he,ne,hz.1,hz.2]

theorem clear_run (z : Zone a base c k) (rb : r 28=base) (rc : r 31=c) (rk : r 26=k)
    (t : Loaded q m) :
    ∃ u, Run a.w a.s clear r m u (25*k) ∧ Empty q m u base c k k :=
  Run.loopState (fun j v => Empty q m v base c k j) 20 (.regEq rk (a.small z.kn))
    ⟨Safe.refl _ _ _ t,rfl,by simp⟩ (fun j hj v e => clear_step z rb rc e hj)
    (by simp only [E.cost]; have := z.kp; omega)

theorem Empty.children (e : Empty q m v base c k k) (b : ℕ) :
    Children q v base c k b [] := by
  intro i hi
  obtain ⟨h1,h2⟩ := e.zero _ hi
  exact ⟨h1,Holds.empty q.Bp h2⟩

end Fast.Tab
