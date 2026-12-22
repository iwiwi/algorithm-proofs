module

public import RangeMode.MachineTest

@[expose] public section

namespace RangeMode.Machine
open RAM

theorem Exec.compile {M c r m u v t} (h : Exec M c r m u v t) {w p}
    (hw : M ≤ 2^w) {s : State} (hs : Same r m s) (hv : Valid w s)
    (atc : At p s.pc (c.code s.pc)) :
    ∃ a k, Path M p w s a k ∧ a.pc = s.pc+c.cost ∧ Same u v a ∧ k ≤ t*c.cost := by
  induction h generalizing s with
  | skip => exact ⟨s,0,.stay s,rfl,hs,Nat.zero_le _⟩
  | set ok =>
    obtain ⟨a,ph,ea,sa⟩ := assigned ok hw hs hv atc
    exact ⟨a,_,ph,ea,sa,by simp only [Nat.one_mul,Nat.le_refl]⟩
  | write ha hb he =>
    obtain ⟨a,ph,ea,sa⟩ := wrote ha hb he hw hs hv atc
    exact ⟨a,_,ph,ea,sa,by simp only [Nat.one_mul,Nat.le_refl]⟩
  | @seq c d _ _ _ _ _ _ t k _ _ ic id =>
    rw [Cmd.code] at atc
    obtain ⟨a,ia,pa,ea,sa,ba⟩ := ic hs hv atc.left
    have rest := atc.right
    rw [Cmd.length,← ea] at rest
    obtain ⟨b,ib,pb,eb,sb,bb⟩ := id sa (pa.valid hv) rest
    refine ⟨b,_,pa.join pb,by rw [Cmd.cost,eb,ea,Nat.add_assoc],sb,?_⟩
    rw [Cmd.cost,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  | @yes x y c d _ _ _ _ t hx hy hxy _ ih =>
    rw [Cmd.code] at atc
    obtain ⟨a,pa,ea,sa⟩ := check hx hy hw hs hv atc.left
    rw [ite_eq_left hxy] at ea
    have rest := atc.right.right
    rw [test_length,List.length_append,Cmd.length,show [jump _].length = 1 from rfl,
      ← ea] at rest
    obtain ⟨b,ib,pb,eb,sb,bb⟩ := ih sa (pa.valid hv) rest
    refine ⟨b,_,pa.join pb,by rw [Cmd.cost]; omega,sb,?_⟩
    rw [Cmd.cost,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega
  | @no x y c d _ _ _ _ t hx hy hxy _ ih =>
    rw [Cmd.code] at atc
    obtain ⟨a,pa,ea,sa⟩ := check hx hy hw hs hv atc.left
    rw [ite_eq_right (Nat.not_le.mpr hxy)] at ea
    have rest := atc.right.left
    rw [test_length,← ea] at rest
    obtain ⟨b,ib,pb,eb,sb,bb⟩ := ih sa (pa.valid hv) rest.left
    have last := rest.right
    rw [Cmd.length,← eb] at last
    obtain ⟨f,pf,ef,sf⟩ := goto (M := M) (w := w) sb last
    refine ⟨f,_,pa.join (pb.join pf),by rw [Cmd.cost]; omega,sf,?_⟩
    rw [Cmd.cost,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  | done hx hy hyx =>
    rw [Cmd.code] at atc
    obtain ⟨a,pa,ea,sa⟩ := check hy hx hw hs hv atc.left
    rw [ite_eq_left hyx] at ea
    exact ⟨a,_,pa,by rw [Cmd.cost]; omega,sa,by rw [Cmd.cost,Nat.one_mul]; omega⟩
  | @more x y c _ _ _ _ _ _ t k hx hy hxy _ _ ic id =>
    have parts := atc
    rw [Cmd.code] at parts
    obtain ⟨a,pa,ea,sa⟩ := check hy hx hw hs hv parts.left
    rw [ite_eq_right (Nat.not_le.mpr hxy)] at ea
    have rest := parts.right
    rw [test_length,← ea] at rest
    obtain ⟨b,ib,pb,eb,sb,bb⟩ := ic sa (pa.valid hv) rest.left
    have last := rest.right
    rw [Cmd.length,← eb] at last
    obtain ⟨f,pf,ef,sf⟩ := goto (M := M) (w := w) sb last
    have ph := pa.join (pb.join pf)
    rw [← ef] at atc
    obtain ⟨z,iz,pz,ez,sz,bz⟩ := id sf (ph.valid hv) atc
    refine ⟨z,_,ph.join pz,by rw [ez,ef],sz,?_⟩
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    rw [Cmd.cost] at bz ⊢
    rw [Nat.mul_add t, Nat.mul_add t]
    omega
  | le _ hk ih =>
    obtain ⟨a,ia,pa,ea,sa,ba⟩ := ih hs hv atc
    exact ⟨a,ia,pa,ea,sa,Nat.le_trans ba (Nat.mul_le_mul_right _ hk)⟩

end RangeMode.Machine
