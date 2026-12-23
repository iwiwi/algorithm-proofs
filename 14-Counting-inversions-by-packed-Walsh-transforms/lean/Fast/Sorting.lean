module

public import Fast.Scatter

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

variable {a : Inv.Scale} {n u i : ℕ} {r x f : Tape} {m v : Heap}

theorem startOrder_run (hr : r 0=n) (hk : Keys a n x) (hx : m 0=x) :
    ∃ v, Run a.w a.s startOrder r m v (10*a.N) ∧ v 0=x ∧ OrderedAt n (v 2) x 1 := by
  obtain ⟨v,hv,ew⟩ := write_vector (b:=2) (d:=0) (a:=cursor) (r0:=6) (f:=cursor)
    (fun i : Fin n => i.val) (hk.ev hr m) (fun i y _ _ => by
      simp only [zero_add]
      have hi := i.isLt.le.trans hk.bound
      have e : Eval a.w a.s (put r 6 i.val) y cursor i.val := .regEq put_eq (a.small hi)
      exact ⟨e,key_cell hi,e⟩)
    (c:=10*a.N) (by
      change 1+2+2*n+n*3 ≤ _
      have := a.npos
      have := hk.bound
      omega)
  exact ⟨v,hv,(ew.only 0 (by decide)).trans hx,
    first_order (fun i hi => by simpa using ew.atIndex ⟨i,hi⟩) _⟩

theorem runRadix_run (hr : r 0=n) (he : r 1=a.K) (hd : r 2=digitRadix a)
    (hk : Keys a n x) (hx : m 0=x) (hf : OrderedAt n (m 2) x 1) :
    ∃ v, Run a.w a.s runRadix r m v (3000*a.N) ∧ v 0=x ∧ OrderedAt n (v 2) x (2^a.w) := by
  let P := fun j (v : Heap) => v 0=x ∧ OrderedAt n (v 2) x (modulusAt a j)
  have h0 : P 0 m := ⟨hx,by simpa [modulusAt] using hf⟩
  change ∃ v, Run a.w a.s runRadix r m v (3000*a.N) ∧ P 16 v
  refine Run.loopState P (180*a.N) (.const (by decide)) h0 ?_ ?_
  · intro j hj v hv
    let r1 := put r 3 j
    let r2 := put r1 4 (modulusAt a j)
    have hz : j*(a.K+1) < a.w := Nat.mul_lt_mul_of_pos_right hj (Nat.succ_pos _)
    have hk1 : Eval a.w a.s r1 v (.reg 1) a.K :=
      .regEq (by simp +decide [r1,he]) (a.small a.kn.le)
    have hk2 := hk1.add .one (a.small a.kn)
    have ej : Eval a.w a.s r1 v (.reg 3) j :=
      .regEq put_eq (a.linear (by have := a.npos; omega))
    have ed := (ej.mul hk2 (a.prod (by have := a.npos; omega)
      (by have := a.kn; omega))).pow hz
    have hr2 : RadixArgs a n (modulusAt a j) r2 :=
      ⟨by simp +decide [r2,r1,hr],by simp +decide [r2,r1,hd],
        put_eq,Nat.pow_pos (by decide),ed.word⟩
    obtain ⟨w,hw,ew,ow⟩ := radixPass_run hr2 hk hv.2 ⟨hv.1,rfl⟩
    have next : modulusAt a (j+1) = modulusAt a j * digitRadix a := by
      rw [modulusAt,modulusAt,digitRadix,add_mul,one_mul,pow_add]
    refine ⟨w,(Run.bind ed hw).more ?_,ew,by rw [next]; exact ow⟩
    change 7 + 160*a.N + 1 ≤ _
    have := a.npos
    omega
  change 1+2+2*16+16*(180*a.N) ≤ _
  have := a.npos
  omega

def Ranked (n : ℕ) (x f : Tape) (i : ℕ) (v : Heap) :=
  v 2=f ∧ (∀ j, j < i → v 0 (f j)=j) ∧ (∀ j, n ≤ j → v 0 j=x j)

theorem putRanks_run (hr : r 0=n) (hk : Keys a n x) (hx : m 0=x) (hf : Listing n (m 2)) :
    ∃ v, Run a.w a.s putRanks r m v (10*a.N) ∧ Ranked n x (m 2) n v := by
  refine Run.loopState (Ranked n x (m 2)) 4 (hk.ev hr m)
    ⟨rfl,by simp,fun i _ => congrFun hx i⟩ ?_ ?_
  · intro i hi v hv
    have h := hi.le.trans hk.bound
    have j := hf.range _ hi
    have e : Eval a.w a.s (put r 6 i) v cursor i := .regEq put_eq (a.small h)
    have ep := e.load (b:=2) (key_cell h) (congrFun hv.1 _) (a.small (j.le.trans hk.bound))
    refine ⟨_,Run.store ep (key_cell (j.le.trans hk.bound)) e,
      (wr_other (by decide)).trans hv.1,?_,?_⟩
    · intro k hki
      rw [wr_self]
      by_cases eq : k=i
      · subst k; exact put_eq
      rw [put_ne (show m 2 k ≠ m 2 i from fun hh => eq (hf.inj k (by omega) _ hi hh))]
      exact hv.2.1 _ (by omega)
    intro k hk'
    rw [wr_self,put_ne (by omega)]
    exact hv.2.2 _ hk'
  change 1+2+2*n+n*4 ≤ _
  have := a.npos
  have := hk.bound
  omega


theorem Ranked.is_input {xs : List ℕ} (h : Ranked xs.length (start xs 0) f xs.length v) :
    v 0=start (indices xs.length (v 0)) 0 := by
  funext i
  by_cases hi : i < xs.length
  · simp [start,index_get hi]
  have h1 := Nat.le_of_not_gt hi
  have h2 : (indices xs.length (v 0)).length ≤ i := by simpa using h1
  rw [h.2.2 i h1]
  simp [start,List.getElem?_eq_none h1,List.getElem?_eq_none h2]

theorem ranking_run {xs : List ℕ} (e : a=scale xs.length)
    (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v ys, Run a.w a.s ranking (init xs.length) (start xs) v (3100*a.N) ∧
      v 0 = start ys 0 ∧ ys.length=xs.length ∧ ys.Perm (List.range ys.length) ∧
      inversions ys=inversions xs ∧
      ∀ i j, i < j → j < xs.length →
        (ys[j]?.getD 0 < ys[i]?.getD 0 ↔ xs[j]?.getD 0 < xs[i]?.getD 0) := by
  let n := xs.length
  let x := start xs 0
  let r := init n
  let r1 := put r 1 a.K
  let r2 := put r1 2 (digitRadix a)
  have h : Keys a n x := by
    constructor
    · rw [e]; exact (Inv.Scale.nlt _).le
    intro i hi
    simpa [x,start,List.getElem?_eq_getElem hi] using hx xs[i] (List.getElem_mem hi)
  have hr : r 0=n := rfl
  have hn : r2 0=n := by simp +decide [r2,r1,hr]
  have he : r2 1=a.K := by simp +decide [r2,r1]
  obtain ⟨v,hv,iv,sv⟩ := runFindK hr (start xs) e
  have ek : Eval a.w a.s r v scratch a.K := evalScratch sv a.kn.le
  have e1 : Eval a.w a.s r1 v (.reg 1) a.K := .regEq put_eq ek.word
  have ew : a.K + 1 < a.w := by unfold Inv.Scale.w; omega
  have eb := (e1.add Eval.one (a.small a.kn)).pow ew
  obtain ⟨m,hm,xm,om⟩ := startOrder_run hn h iv
  obtain ⟨w,hw,xw,ow⟩ := runRadix_run hn he put_eq h xm om
  obtain ⟨z,hz,oz⟩ := putRanks_run hn h xw ow.toListing
  have perm := (ow.inverse oz.2.1).perm
  refine ⟨z,indices n (z 0),(hv.seq (.bind ek (.bind eb (hm.seq (hw.seq hz))))).more ?_,
    oz.is_input,indices_length _ _,by rw [indices_length]; exact perm,ow.inversions h.small oz.2.1,?_⟩
  · change 40*a.N+(2+(5+(10*a.N+(3000*a.N+10*a.N+1)+1)+1)+1)+1 ≤ _
    have := a.npos
    omega
  intro i j hij hj
  have hi := hij.trans hj
  rw [index_get hj,index_get hi]
  simpa only [x,start,ite_true] using ow.invert h.small oz.2.1 hi hj hij

/-- Full-word inputs are reduced to permutations by stable ranks. -/
def onWords := ranking ▷ Fast.Tab.program

theorem onWords_run {xs : List ℕ} (e : a=scale xs.length)
    (hx : ∀ y ∈ xs, y < 2^a.w) :
    ∃ v, Run a.w a.s onWords (init xs.length) (start xs) v (3200*a.N + budget a) ∧
      v 1 0=inversions xs := by
  obtain ⟨w,ys,hw,sw,hl,hp,hc,_⟩ := ranking_run e hx
  obtain ⟨v,hv,ev⟩ := from_bank (a:=a) sw (by rw [hl,e]) hp
  rw [hl] at hv
  refine ⟨v,(hw.seq hv).more ?_,ev.trans hc⟩
  have := a.npos
  omega
end Fast.Tab
