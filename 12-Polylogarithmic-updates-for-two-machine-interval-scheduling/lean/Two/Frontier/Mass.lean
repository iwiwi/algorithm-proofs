module
public import Two.Frontier.Motion

@[expose] public section
namespace Two.Motion

variable {w : Motion}

theorem Ok.mass (_v : w.Ok) (u : 0<w.old.h) :
    (w.kid false).mass+(w.kid true).mass≤w.mass := by
  have a (b : Bool) : (w.kid b).mass =
      if (w.kid b).hit then w.old.h-1+1+w.old.H+(if w.old.h-1=0 then 0 else w.old.H)
      else if w.hit then (if w.old.h-1=0 then w.old.H+1 else 1) else 0 := by
    simp [Motion.mass,kid,propagate,Zone.kid]
    rfl
  rw [a,a,Motion.mass]
  have j := points u
  unfold n at j
  by_cases x : (w.kid false).hit <;> by_cases y : (w.kid true).hit <;>
    by_cases z : w.hit <;> by_cases h : w.old.h-1=0 <;>
    simp [x,y,z,h,Nat.ne_of_gt u] at j ⊢ <;> omega

end Two.Motion
