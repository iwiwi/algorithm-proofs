module

public import Interval.LiveFuseEval

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def slicing (cut : Point τ → Rope τ → Proc (Rope τ))
    (k : Point τ) (s : Input τ) : Proc (Input τ) :=
  let u := cut k s.old.full
  let v := cut k s.old.mask
  let g := cut k s.base
  ⟨⟨⟨v.value,u.value⟩,g.value⟩,call (u.code ⋄ v.code ⋄ g.code)⟩

theorem slicing_ok {cut : Point τ → Rope τ → Proc (Rope τ)} {clip : Point τ → Rope τ → Made τ}
    (run : ∀ k t, Performs (cut k t) (clip k t)) (k : Point τ) (s : Input τ) :
    let y := trim clip k s
    Exact (slicing cut k s) y.part y.steps y.steps := by
  obtain ⟨a,b,c⟩ := run k s.old.full
  obtain ⟨e,f,g⟩ := run k s.old.mask
  obtain ⟨u,w,q⟩ := run k s.base
  simp only [slicing,trim,a,e,u]
  exact ⟨rfl,by simp only [call_time,Trace.time,b,f,w,Nat.add_assoc],
    by simp only [call_high,Trace.high]; omega⟩

def assembling : Plan τ → Input τ → Proc (Table τ)
  | .page cmd,s => .pure (takePage s cmd)
  | .node k l r,s =>
    let u := slicing cutL k s
    let v := slicing cutR k s
    let i := assembling l u.value
    let j := assembling r v.value
    let top := fusing k i.value j.value
    ⟨top.value,call (u.code ⋄ v.code ⋄ i.code ⋄ j.code ⋄ top.code)⟩

theorem assembling_ok (p : Plan τ) (s : Input τ) :
    Produces (assembling p s) (assemble p s) := by
  induction p generalizing s with
  | page => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | node k l r il ir =>
    obtain ⟨a,b,c⟩ := slicing_ok cutL_ok k s
    obtain ⟨e,f,g⟩ := slicing_ok cutR_ok k s
    obtain ⟨i,it,ih⟩ := il (frontPart k s).part
    obtain ⟨j,jt,jh⟩ := ir (backPart k s).part
    obtain ⟨u,w,q⟩ := fusing_ok k (assemble l (frontPart k s).part).out
      (assemble r (backPart k s).part).out
    unfold frontPart backPart at *
    simp only [assembling,assemble,frontPart,backPart,a,e,i,j]
    exact ⟨u,by simp only [call_time,Trace.time,b,f,it,jt,w]; omega,
      by simp only [call_high,Trace.high]; omega⟩

end Eval
end Interval.Live
