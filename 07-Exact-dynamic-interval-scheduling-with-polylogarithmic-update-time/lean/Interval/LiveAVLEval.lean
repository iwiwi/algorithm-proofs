module

public import Interval.LivePlanning

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

abbrev Performs (z : Proc (Rope τ)) (m : Made τ) := Exact z m.tree m.steps m.steps

def melding (k : Point τ) : Nat → Rope τ → Rope τ → Proc (Rope τ)
  | 0,l,r => .pure (fork k l r)
  | n+1,l,r =>
    if r.height+1 < l.height then
      match l with
      | .node _ _ _ x u v =>
        let z := melding k n v r
        ⟨link x u z.value,call z.code⟩
      | _ => .pure (fork k l r)
    else if l.height+1 < r.height then
      match r with
      | .node _ _ _ x u v =>
        let z := melding k n l u
        ⟨link x z.value v,call z.code⟩
      | _ => .pure (fork k l r)
    else .pure (fork k l r)

theorem melding_ok (k : Point τ) (n : Nat) (l r : Rope τ) :
    Performs (melding k n l r) (meld k n l r) := by
  induction n generalizing l r with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [melding.eq_def,meld.eq_def]
    dsimp only
    split
    · cases l with
      | run => exact ⟨rfl,rfl,Nat.le_refl _⟩
      | node _ _ _ x u v =>
        obtain ⟨e,t,s⟩ := ih v r
        exact ⟨by simp only [e], by simp only [call_time,t],by simp only [call_high]; exact Nat.add_le_add_left s 1⟩
    · split
      · cases r with
        | run => exact ⟨rfl,rfl,Nat.le_refl _⟩
        | node _ _ _ x u v =>
          obtain ⟨e,t,s⟩ := ih l u
          exact ⟨by simp only [e],by simp only [call_time,t],by simp only [call_high]; exact Nat.add_le_add_left s 1⟩
      · exact ⟨rfl,rfl,Nat.le_refl _⟩

def joining (k : Point τ) (l r : Rope τ) := melding k (l.height+r.height+1) l r

theorem joining_ok (k : Point τ) (l r : Rope τ) :
    Performs (joining k l r) (Rope.join k l r) := melding_ok ..

def cutL (y : Point τ) : Rope τ → Proc (Rope τ)
  | .run v => .pure (.run v)
  | .node _ _ _ k l r =>
    if y.lt k then
      let a := cutL y l
      ⟨a.value,call a.code⟩
    else if k.lt y then
      let a := cutL y r
      let b := joining k l a.value
      ⟨b.value,call (a.code ⋄ b.code)⟩
    else .pure l

def cutR (y : Point τ) : Rope τ → Proc (Rope τ)
  | .run v => .pure (.run v)
  | .node _ _ _ k l r =>
    if k.lt y then
      let a := cutR y r
      ⟨a.value,call a.code⟩
    else if y.lt k then
      let a := cutR y l
      let b := joining k a.value r
      ⟨b.value,call (a.code ⋄ b.code)⟩
    else .pure r

theorem cutL_ok (y : Point τ) (t : Rope τ) : Performs (cutL y t) (Rope.before y t) := by
  induction t with
  | run => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | node _ _ _ k l r il ir =>
    rw [cutL,Rope.before]
    split
    · exact ⟨il.eq,by simp only [call_time,il.ticks],by simp only [call_high]; exact Nat.add_le_add_left il.space 1⟩
    split
    · obtain ⟨e,t,h⟩ := joining_ok k l (Rope.before y r).tree
      simp only [ir.eq]
      exact ⟨e,by simp only [call_time,Trace.time,ir.ticks,Nat.add_assoc,t],
        by simp only [call_high,Trace.high]; have := ir.space; omega⟩
    · exact ⟨rfl,rfl,Nat.le_refl _⟩

theorem cutR_ok (y : Point τ) (t : Rope τ) : Performs (cutR y t) (Rope.after y t) := by
  induction t with
  | run => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | node _ _ _ k l r il ir =>
    rw [cutR,Rope.after]
    split
    · exact ⟨ir.eq,by simp only [call_time,ir.ticks],by simp only [call_high]; exact Nat.add_le_add_left ir.space 1⟩
    split
    · obtain ⟨e,t,h⟩ := joining_ok k (Rope.after y l).tree r
      simp only [il.eq]
      exact ⟨e,by simp only [call_time,Trace.time,il.ticks,Nat.add_assoc,t],
        by simp only [call_high,Trace.high]; have := il.space; omega⟩
    · exact ⟨rfl,rfl,Nat.le_refl _⟩

end Eval
end Interval.Live
