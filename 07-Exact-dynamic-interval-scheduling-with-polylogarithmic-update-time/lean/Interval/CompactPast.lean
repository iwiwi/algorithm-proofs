module

public import Interval.CompactFile

@[expose] public section

/-! A bounded, past-only comparison axis for the compact state. No
access to the next command or its endpoints at the time of export. -/
namespace Interval.Compact
open Direct
variable {τ : Domain}

structure Past (w : Params) (s : Direct.Store τ) (p : Pool τ.T) (axis : Times τ) : Prop where
  young : s.age < w.n
  size : axis.length ≤ 2*w.n + 2*s.age
  all : ∀ X : Times τ, axis ⊆ X → World w X →
    ∃ m, Direct.Active w X s.age s.core p m

variable {w : Params} {s : Direct.Store τ} {p : Pool τ.T}
  {e : Edit τ.T} {axis X : Times τ}

def extend (s : Direct.Store τ) (axis : Times τ) (e : Edit τ.T) :=
  if s.age = 0 then poolTimes (Direct.members s.core.frames) else editTimes [e] ++ axis

theorem begin_past (v : Valid w.n p) :
    Past w (Direct.openStore w p).state p (poolTimes p) := by
  obtain ⟨len,seen⟩ := poolTimes_ok p
  have sz := v.2.1
  refine ⟨w.pos,by simp only [Direct.openStore]; omega,?_⟩
  intro X sub world
  have known : Seen X p := fun i m => ⟨sub (seen _ m).1,sub (seen _ m).2⟩
  obtain ⟨money,active,_⟩ := Direct.begin_ok world known v
  exact ⟨money,active⟩

theorem Past.exists_active (h : Past w s p axis) :
    World w axis ∧ ∃ m, Direct.Active w axis s.age s.core p m := by
  have size := h.size
  have age := h.young
  have u : World w axis := by unfold World; omega
  exact ⟨u,h.all axis (List.Subset.refl _) u⟩

theorem before_reset (h : Past w s p axis) (legal : Legal w.n p e) :
    World w (editTimes [e] ++ axis) ∧
    ∃ m, Direct.Active w (editTimes [e] ++ axis) (s.age+1)
      (Direct.stage w s.core e).core (applyEdit p e) m := by
  obtain ⟨len,cover⟩ := editTimes_ok [e]
  rw [List.length_cons,List.length_nil] at len
  have size := h.size
  have age := h.young
  have world : World w (editTimes [e] ++ axis) := by
    rw [World,List.length_append]; omega
  obtain ⟨_,act⟩ := h.all _ (fun _ m => List.mem_append_right _ m) world
  have seen := (cover _ (List.mem_cons_self ..)).sub
    (Y := editTimes [e] ++ axis) (fun _ m => List.mem_append_left _ m)
  obtain ⟨_,money,good,_⟩ := Direct.stage_ok world act age legal seen
  exact ⟨world,money,good⟩

theorem step_past (h : Past w s p axis) (legal : Legal w.n p e) :
    let next := (Direct.advance w s e).state
    Past w next (applyEdit p e) (extend next axis e) := by
  have age := h.young
  have size := h.size
  obtain ⟨world1,_,after⟩ := before_reset h legal
  obtain ⟨len,cover⟩ := editTimes_ok [e]
  rw [List.length_cons,List.length_nil] at len
  simp only [Direct.advance]
  split
  next test =>
    simp only [extend,Nat.succ_ne_zero,ite_false]
    refine ⟨test.1,by simp only [List.length_append]; omega,?_⟩
    intro X sub world
    obtain ⟨_,act⟩ := h.all X (fun _ m => sub (List.mem_append_right _ m)) world
    have seen := (cover _ (List.mem_cons_self ..)).sub (Y := X)
      (fun _ m => sub (List.mem_append_left _ m))
    obtain ⟨_,money,good,_⟩ := Direct.stage_ok world act age legal seen
    exact ⟨money,good⟩
  next test =>
    simp only [extend,ite_true]
    obtain ⟨q,_,ch,pm,_⟩ := after.ledger
    have see : Seen (editTimes [e] ++ axis) (applyEdit p e) :=
      fun _ m => ch.zone.seen _ (pm.symm.subset m)
    obtain ⟨_,opened,_⟩ := Direct.reset_ok after (by omega) world1 see
    have perm := opened.contents
    obtain ⟨count,seen⟩ := poolTimes_ok (Direct.members (Direct.reset w (Direct.stage w s.core e).core).core.frames)
    rw [perm.length_eq] at count
    have sz := after.valid.2.1
    refine ⟨w.pos,by omega,?_⟩
    intro X sub world
    have seen' : Seen X (applyEdit p e) := by
      intro i m
      have ku := seen i (perm.symm.subset m)
      exact ⟨sub ku.1,sub ku.2⟩
    obtain ⟨money,good,_⟩ := Direct.reset_ok after (by omega) world seen'
    exact ⟨money,good⟩

end Interval.Compact
