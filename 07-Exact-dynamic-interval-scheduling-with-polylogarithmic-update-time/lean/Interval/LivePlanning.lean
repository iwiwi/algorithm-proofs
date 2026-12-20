module

public import Interval.LiveEmission

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def planCells : Plan τ → Nat
  | .page _ => 1
  | .node _ l r => planCells l+planCells r+1

/-- Each active record becomes the corresponding plan record.
The completed left child stays allocated through the right call. -/
def planning : Nat → Nat → Commands τ → Proc (Median τ)
  | 0,_,xs => .pure ⟨.page .clear,xs,1⟩
  | d+1,n,xs =>
    if n ≤ 1 then .pure ⟨.page ((xs.head?.map Prod.snd).getD .clear),xs.tail,1⟩
    else
      let l := planning d (n/2) xs
      let r := planning d (n-n/2) l.value.rest
      ⟨⟨.node (firstKey l.value.rest) l.value.plan r.value.plan,
          r.value.rest,l.value.ticks+r.value.ticks+1⟩,
        call (l.code ⋄ .hold l.value.ticks r.code)⟩

theorem planning_ok (d n : Nat) (xs : Commands τ) (room : n ≤ d) :
    let m := gather d n xs
    Exact (planning d n xs) m m.ticks m.ticks ∧ planCells m.plan = m.ticks ∧ n ≤ m.ticks := by
  induction d generalizing n xs with
  | zero => exact ⟨⟨rfl,rfl,Nat.le_refl _⟩,rfl,Nat.le_trans room (Nat.zero_le _)⟩
  | succ d ih =>
    rw [planning,gather]
    split
    · exact ⟨⟨rfl,rfl,Nat.le_refl _⟩,rfl,by assumption⟩
    · obtain ⟨⟨lv,lt,lh⟩,ls,lp⟩ := ih (n/2) xs (by omega)
      obtain ⟨⟨rv,rt,rh⟩,rs,rp⟩ := ih (n-n/2) (gather d (n/2) xs).rest (by omega)
      simp only [lv,rv,planCells,ls,rs]
      exact ⟨⟨rfl,by simp only [call_time,Trace.time,lt,rt]; omega,
        by simp only [call_high,Trace.high]; omega⟩,trivial,by omega⟩

end Eval
end Interval.Live
