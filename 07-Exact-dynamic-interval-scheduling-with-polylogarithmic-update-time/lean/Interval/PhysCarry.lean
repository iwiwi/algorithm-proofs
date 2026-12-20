module

public import Interval.PhysPop

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def pushing (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat)
    (xs : Pool τ.T) (p : Ptr τ) : StackOp τ :=
  let z := construct w none t h xs (current h p)
  let m := save z.mem r z.value.out p
  ⟨m.mem,⟨m.value,1+z.value.heap⟩,call z.code⟩

def carrying (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat)
    (xs : Pool τ.T) : Nat → Ptr τ → StackOp τ
  | 0,p => pushing w t h r xs p
  | k+1,p =>
    match peekF h p with
    | none => pushing w t h r xs p
    | some b =>
      if b.rank = r then
        let a := enumerate h (h.length+1) b.patch.bag
        let z := carrying w t h (r+1) (xs++a.value) k b.next
        ⟨z.mem,z.value,call (.hold xs.length a.code ⋄
          .hold (2*xs.length+a.value.length) (scanList xs)) ⋄ z.code⟩
      else pushing w t h r xs p

variable {B n k r : Nat} {t : Tree τ} {h : Heap τ} {p : Ptr τ} {s : Frames τ} {xs : Pool τ.T}

theorem pushing_ok (w : Params) (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (root : NamesF h p s) (boards : Boards n t s) (keys : Keys n xs) (rank : r ≤ B) :
    Stacked B n t h (pushing w t h r xs p) (Eval.pushing w t r xs s) := by
  have v := construct_ok w none ok lim le (current_ok root) boards.current keys
  obtain ⟨u,z⟩ := save_ok v.grow.clean lim rank v.root v.bound (v.grow.lift root)
  simp only [pushing,Eval.pushing]
  exact ⟨(v.grow.add u).le (by dsimp only; omega),z,⟨v.bound,boards⟩,
    by simp only [v.heap],by simp only [v.code]⟩

theorem carrying_ok (w : Params) (ok : Clean B h) (lim : n ≤ B) (le : leaves t ≤ B)
    (root : NamesF h p s) (boards : Boards n t s) (keys : Keys n xs)
    (room : r+s.length ≤ B) (f : level p < k) :
    Stacked B n t h (carrying w t h r xs k p) (Eval.carrying w t r xs s) := by
  induction s generalizing k p r xs with
  | nil =>
    cases k with
    | zero => exact pushing_ok w ok lim le root boards keys (by omega)
    | succ =>
      simp only [carrying,Eval.carrying,peek_nil root]
      exact pushing_ok w ok lim le root boards keys (by omega)
  | cons b bs ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,e,rank,_,head,tail,len⟩ := unpack ok root f
      simp only [carrying,Eval.carrying,e,rank,
        enumerate_eq ok.order head.bag (ample head.bag)]
      split
      · have items : Keys n (Eval.enumerate b.patch.bag).value := by
          rw [enumerate_value]; exact boards.1.here.slots
        have v := ih (r:=r+1) tail boards.2 (keys.join items) (by rw [List.length_cons] at room; omega) len
        exact ⟨v.grow,v.root,v.bound,v.heap,by simp only [v.code]⟩
      · exact pushing_ok w ok lim le root boards keys (by omega)

end Phys
end Interval.Live
