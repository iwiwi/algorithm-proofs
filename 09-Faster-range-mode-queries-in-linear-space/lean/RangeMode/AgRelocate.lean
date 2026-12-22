module

public import RangeMode.AgCall

@[expose] public section

namespace RangeMode.AG
open RAM Machine

def relocate (k : Nat) : Instr → Instr
  | .branchLE i j d => .branchLE i j (k+d)
  | s => s

def isPure : Instr → Bool
  | .store _ _ => false
  | _ => true

def advance (k : Nat) (s : State) : State := ⟨k+s.pc,s.reg,s.mem⟩

theorem relocate_step (k w : Nat) (s : State) (i : Instr) :
    advance k (exec w s i)=exec w (advance k s) (relocate k i) := by
  cases i <;> simp only [exec,relocate,advance,Nat.add_assoc]
  split <;> rfl

theorem relocate_ok {M N : Nat} {i : Instr} {s : State}
    (h : Machine.Access M s i) (hm : M≤N) (k : Nat) :
    Machine.Access N (advance k s) (relocate k i) := by
  cases i <;> first | exact trivial | exact Nat.lt_of_lt_of_le h hm

theorem pure_step (k : Nat) (a : Arena) (s : State) (i : Instr)
    (h : a.lo=0 ∨ isPure i) :
    EqTo a.lo (exec a.w (advance k s) (relocate k i)).mem (advance k s).mem := by
  rcases h with h|h
  · rw [h]; intro i hi; omega
  cases i <;> first | exact EqTo.refl _ _ | contradiction

theorem relocate_path {a : Arena} {q p : Program} {M k : Nat} {s v : State} {t : Nat}
    (h : Machine.Path M q a.w s v t)
    (hm : M≤a.hi) (hr : a.lo=0 ∨ q.all isPure)
    (ha : At p k (q.map (relocate k))) :
    Trace a p (advance k s) (advance k v) t := by
  induction h with
  | stay => exact Trace.nil ..
  | @step s i hf hi =>
    rw [relocate_step]
    refine Trace.step (ha _ _ ?_) (relocate_ok hi hm _) (pure_step _ _ _ _ ?_)
    · rw [List.getElem?_map,hf]; rfl
    exact hr.imp_right fun he => List.all_eq_true.mp he i (List.mem_of_getElem? hf)
  | join _ _ u v => exact u.thenDo v

def Block.command (c : Cmd) : Block where
  len := c.cost
  code k := (c.code 0).map (relocate k)
  length k := by rw [List.length_map,Cmd.length]

theorem viaExec {a : Arena} {c : Cmd} {r m u v x : Tape} {t M : Nat}
    (h : Exec M c r m u v t) (hw : M≤2^a.w) (hn : M≤a.hi)
    (hr : a.lo=0 ∨ (c.code 0).all isPure)
    (hs : Same r m ⟨0,x,m⟩) (hv : Valid a.w ⟨0,x,m⟩) :
    ∃ y, Goes a (Block.command c) x m y v (t*c.cost) ∧ Same u v ⟨0,y,v⟩ := by
  obtain ⟨z,k,hk,hz,he,ht⟩ := h.compile hw hs hv (At.here (c.code 0))
  refine ⟨z.reg,?_,⟨he.1,rfl⟩⟩
  intro pc p ha _
  have hh := relocate_path hk hn hr (p:=p) (k:=pc) ha
  refine ⟨k,ht,?_⟩
  simp only [advance,hz,he.2,Nat.zero_add,Nat.add_zero] at hh
  exact hh

theorem dispatch_pure : (Fine.dispatch.code 0).all isPure := by decide

theorem finish_pure : (Concrete.finish.code 0).all isPure := by decide

end RangeMode.AG
