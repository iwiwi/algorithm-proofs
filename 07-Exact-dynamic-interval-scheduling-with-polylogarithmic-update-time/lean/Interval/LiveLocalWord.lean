module

public import Interval.LiveNumbers

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

variable {w : Params} {s : Store τ} {xs : Pool τ.T} {e : Edit τ.T}
  {es : List (Edit τ.T)} {c : Nat}

theorem block_bound (tight : Narrow w) : block w ≤ 120000*w.n^1 := by
  have := narrow_line tight
  rw [Nat.pow_one]; unfold block; omega

theorem rate_bound (tight : Narrow w) : editTime w ≤ 480000000000*w.n^3 := by
  have a : line w ≤ 2*w.n^1 := by rw [Nat.pow_one]; exact narrow_line tight
  have rate : line w ^ 2 ≤ 4*w.n^2 := by rw [Nat.pow_two]; exact product a a
  have b : 3*stageRate w+15001 ≤ 4000000*w.n^2 := by
    have := powers w.pos
    unfold stageRate; omega
  exact product (block_bound tight) b

theorem funds (inv : Invariant w s xs es c) (tight : Narrow w) :
    c ≤ 16000000000000*w.n^4 := by
  obtain ⟨_,_,_,_,act,e⟩ := inv.ledger
  have b := allowance act (Nat.le_of_lt inv.young) tight
  have cap : block w*_ ≤ 240000000000*w.n^4 := product (block_bound tight) b
  have young : s.age ≤ 1*w.n^1 := by simpa using! Nat.le_of_lt inv.young
  have age : block w*s.age ≤ 120000*w.n^2 := product (block_bound tight) young
  have delta := inv.small
  have := powers w.pos
  unfold capacity stackCap at delta
  rw [e,charge]
  omega

theorem edit_work (inv : Invariant w s xs (e::es) c) (tight : Narrow w) (ok : Legal w.n xs e) :
    (advance w s e).work ≤ 17000000000000*w.n^4 := by
  obtain ⟨_,_,_,_,_,bill⟩ := advance_ok tight inv ok
  have := powers w.pos
  have := rate_bound tight
  have := funds inv tight
  omega

theorem boot_work (valid : Valid w.n xs) (tight : Narrow w) :
    (openStore w xs).work ≤ 17000000000000*w.n^4 := by
  obtain ⟨_,_,_,_,_,bill⟩ := openStore_ok tight valid []
  have b : 6400*(xs.length+1) ≤ 12800*w.n^1 := by
    have := valid.2.1
    have := w.pos
    rw [Nat.pow_one]; omega
  have t : opening w xs.length ≤ 1536000000*w.n^2 := product (block_bound tight) b
  have := powers w.pos
  omega

theorem old_data (inv : Invariant w s xs es c) (tight : Narrow w)
    (d : RAM.Resident s) (shape : Eval.Shape w.w s.core.slots) :
    d.cells.length + Eval.outsideCore s.core ≤ 150000000000000*w.n := by
  have := Model.host_live inv shape
  have a := d.fits
  have b := inv.seed
  have e := inv.small
  have := w.pos
  unfold Narrow at tight
  unfold Eval.hostCap at *
  unfold Store.live at a
  unfold capacity stackCap at b e
  omega

theorem result_bound {y : Result (Model.State τ)} {r : Result (Store τ)}
    {prior : Nat} (ex : Model.Realizes y r prior)
    (past : prior ≤ 150000000000000*w.n)
    (t : r.work ≤ 17000000000000*w.n^4) (p : r.peak ≤ K*w.n) :
    y.work ≤ span w.n ∧ y.peak ≤ span w.n := by
  have a := ex.time
  have b := ex.space
  have := powers w.pos
  unfold span K at *
  omega

theorem available (n : Nat) (pos : 0 < n) :
    n < span n ∧ 2*n+2 < span n ∧ K*n ≤ span n ∧
    14000000000000*n+1 < span n := by
  have := powers pos
  unfold span K
  omega

end Width
end Interval.Live
