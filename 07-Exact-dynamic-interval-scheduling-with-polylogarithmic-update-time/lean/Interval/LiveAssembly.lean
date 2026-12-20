module

public import Interval.LiveClip

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {s : Input τ} {t : Table τ} {l : Rope τ}

def slicing (clip : Point τ → Rope τ → Made τ)
    (cut : ∀ {h : Heap τ} {t : Rope τ} (k : Point τ), R h t → M h (clip k t))
    (k : Point τ) (p : S h s) :
    Run h (3*(trim clip k s).steps) (fun g => S g (trim clip k s).part) := by
  let ⟨_,i,a⟩ := cut k p.old.full
  let ⟨_,j,b⟩ := cut k (p.old.mask.up i)
  let ⟨_,q,c⟩ := cut k (p.base.up (i.add j))
  exact ⟨_,((i.add j).add q).weaken (by simp only [trim]; omega),
    ⟨⟨b.up q,a.up (j.add q)⟩,c⟩⟩

def taking (p : S h s) (act : Action τ) : T h (takePage s act) := by
  cases act with
  | keep => exact p.old
  | paint _ => exact ⟨flat ..,flat ..⟩
  | clear => exact ⟨flat ..,p.base⟩

def assembling {h : Heap τ} {s : Input τ} (plan : Plan τ) (p : S h s) :
    MadeT h (assemble plan s) := by
  cases plan with
  | page cmd => exact .pure (taking p cmd)
  | node k l r =>
    let ⟨_,i,u⟩ := slicing Rope.before (fun x y => cutL x y) k p
    let ⟨_,j,v⟩ := slicing Rope.after (fun x y => cutR x y) k (p.up i)
    let ⟨_,a,left⟩ := assembling l (u.up j)
    let ⟨_,b,right⟩ := assembling r (v.up a)
    rw [assemble]
    exact (fusing k (left.up b) right).pre (((i.add j).add a).add b)
      (by simp only [frontPart,backPart]; omega)

def blankPtr (h : Heap τ) : T h (blank τ) := ⟨flat ..,flat ..⟩

def compiling (p : S h s) (bc : Batch τ) :
    Run h (3*(compile s bc).heap) (fun g => T g (compile s bc).page) :=
  (assembling (gather bc.leaves bc.leaves bc.actions).plan p).budget (by simp only [compile]; omega)

def fresh (w : Params) (x : Point τ) (base : R h l) (u v : Face τ) (high : Bool) :
    let z := freshPage w x l u v high
    Run h (3*z.heap) (fun g => T g z.page) := by
  simp only [freshPage]
  split
  · exact compiling (s:=newInput l) ⟨blankPtr h,base⟩ _
  · exact .pure (blankPtr h)

def edit (w : Params) (x : Point τ) (old : T h t) (base : R h l)
    (u v : Face τ) (y : Point τ) (high : Bool) :
    let z := editPage w x t l u v y high
    Run h (3*z.heap) (fun g => T g z.page) := by
  simp only [editPage]
  split
  · exact compiling (s:=⟨t,l⟩) ⟨old,base⟩ _
  · exact .pure (blankPtr h)

/-- Only the pointer into the new base is an input to assembly.
The old arena supplies inline commands, never addresses. -/
def copying (old : Table τ) (base : R h l) :
    let z := copyPage old l
    Run h (3*z.work) (fun g => T g z.page) := by
  simp only [copyPage]
  split
  · let cmd := send .bot old.mask []
    exact (assembling (s:=newInput l) (gather cmd.leaves cmd.leaves cmd.actions).plan
      ⟨blankPtr h,base⟩).budget (by simp only [cmd,compile]; omega)
  · exact .pure (blankPtr h)

end RAM
end Interval.Live
