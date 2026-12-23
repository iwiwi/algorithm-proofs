module

public import Inv.Grouping

@[expose] public section
namespace Inv.RAM
open E

variable {q : Scale} {r : Tape} {m u : Heap} {b a p k x : Nat} {xs ys : List Nat}

theorem runRoute (g : Groups q b a p r) (lay : Level q b a p) (h : Grouped q m u xs b a p)
    (hlen : ∀ i, i < p → (row xs b a i).length ≤ b*a) (hx : x < q.N) (rx : r 14 = x) :
    ∃ v, Run q.w q.s routeCode r u v 76 ∧ Grouped q m v (xs ++ [x]) b a p := by
  have ex : Eval q.w q.s r u (reg 14) x := .regEq rx (q.small (Nat.le_of_lt hx))
  have es : Eval q.w q.s r u (reg 12) (b*a) := .regEq g.rs (q.small lay.size)
  let j := x/(b*a)
  have hj := lay.parent hx
  have hj' : j < q.s := Nat.lt_of_lt_of_le hj (Nat.le_trans lay.pn
    (Nat.le_mul_of_pos_left _ (by decide)))
  have hl := hlen j hj
  have er : Eval q.w q.s (put r 15 j) u (reg 15) j := .regEq put_eq (q.addr hj')
  have el := er.load (b := 2) hj' (h.lengths j hj) (q.small (Nat.le_trans hl lay.size))
  have g1 := (g.extendAt 15 j (by decide)).extendAt 16 (row xs b a j).length (by decide)
  have ins := runInsert g1 lay hj (lay.digits xs j) hl (h.words j hj)
    hx (by simp [rx]) (by simp [j]) put_eq
  exact ⟨_, (Run.bind (ex.div es lay.sp) (.bind el ins)).more (by decide), h.insert lay hx hlen⟩

theorem runFetch (g : Groups q b a p r) (lay : Level q b a p) (h : Grouped q m u xs b a p)
    (hlen : ∀ i, i < p → (row xs b a i).length ≤ b*a)
    (hy : ys.length ≤ q.N) (input : m 0 = start ys 0)
    (rn : r 0 = ys.length) (rk : r 13 = k) (hk : k < q.N)
    (hp : k < (padded ys q.N).length) (hx : (padded ys q.N)[k] < q.N) :
    ∃ v, Run q.w q.s fetchCode r u v 84 ∧
      Grouped q m v (xs ++ [(padded ys q.N)[k]]) b a p := by
  let x := (padded ys q.N)[k]
  have ei : Eval q.w q.s r u (reg 13) k := .regEq rk (q.small (Nat.le_of_lt hk))
  have en : Eval q.w q.s r u (reg 0) ys.length := .regEq rn (q.small hy)
  obtain ⟨v,hv,hg⟩ := runRoute (g.extendAt 14 x (by decide)) lay h hlen hx put_eq
  refine ⟨v,?_,hg⟩
  by_cases h1 : k < ys.length
  · have he : u 0 k = x := by
      rw [h.stable.input, input]
      simp only [start, ite_true, List.getElem?_eq_getElem h1, Option.getD_some, x, padded,
        List.getElem_append_left h1]
    have ha : k < q.s := by unfold Scale.s; omega
    exact (Run.yes (ei.lt en h1) (by decide)
      (.bind (ei.load ha he (q.small (Nat.le_of_lt hx))) hv)).more (by decide)
  · have hl := Nat.le_of_not_gt h1
    have he : k = x := by
      simp only [x, padded, List.getElem_append_right hl, List.getElem_range', Nat.one_mul]
      omega
    exact (Run.no (ei.ge en hl) (.bind (ei.change he) hv)).more (by decide)

theorem runGroup (g : Groups q b a p r) (lay : Level q b a p)
    (hp : (padded ys q.N).Perm (List.range q.N)) (hy : ys.length ≤ q.N)
    (input : m 0 = start ys 0) (rn : r 0 = ys.length) (ht : Table q m) :
    ∃ u, Run q.w q.s groupCode r m u (110*q.N) ∧ Grouped q m u (padded ys q.N) b a p := by
  obtain ⟨v,hv,gv⟩ := runClear g lay ht
  let X := padded ys q.N
  have hx : X.length = q.N := hp.length_eq.trans (List.length_range)
  have h0 : Grouped q m v (X.take 0) b a p := by simpa using gv
  have step (i : Nat) (hi : i < q.N) (z : Heap) (hz : Grouped q m z (X.take i) b a p) :
      ∃ w, Run q.w q.s fetchCode (put r 13 i) z w 84 ∧ Grouped q m w (X.take (i+1)) b a p := by
    have hi' : i < X.length := by omega
    rw [List.take_succ_eq_append_getElem hi']
    have hl := List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hi'))
    exact runFetch (g.extendAt 13 i (by decide)) lay hz
      (fun j hj => lay.prefixLength hp j hj i) hy input (by simp [rn]) put_eq hi hi' hl
  obtain ⟨z,run,out⟩ := Run.loopState (i := 13) (p := fetchCode) (t := 3+86*q.N)
    (fun i z => Grouped q m z (X.take i) b a p) 84 g.en h0 step (by simp only [E.cost]; omega)
  rw [List.take_of_length_le (Nat.le_of_eq hx)] at out
  exact ⟨_,(Run.seq hv run).more (by have := lay.pn; have := q.npos; omega),out⟩

end Inv.RAM
