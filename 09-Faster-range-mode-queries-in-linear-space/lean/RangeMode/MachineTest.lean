module

public import RangeMode.MachineCmd

@[expose] public section

namespace RangeMode.Machine
open RAM

theorem paired {x y : Exp} {M w r m}
    (hx : x.ok M r m) (hy : y.ok M r m) (hw : M ≤ 2^w)
    {s : State} (hs : Same r m s) (hv : Valid w s) {p} (hc : At p s.pc (pair x y)) :
    ∃ a, Path M p w s a (pair x y).length ∧ a.pc = s.pc+(pair x y).length ∧
        Same r m a ∧ a.reg (temp 0) = x.val r m ∧ a.reg (temp 1) = y.val r m := by
  unfold pair at hc ⊢
  obtain ⟨a,pa,ea,sa,_,va⟩ := Exp.compile hx hw hs hv hc.left
  have rest := hc.right
  rw [← ea] at rest
  obtain ⟨b,pb,eb,sb,rb,vb⟩ := Exp.compile hy hw sa (pa.valid hv) rest
  rw [List.length_append]
  exact ⟨b,pa.join pb,by omega,sb,(rb 0 (by decide)).trans va,vb⟩

theorem check {x y : Exp} {M w r m}
    (hx : x.ok M r m) (hy : y.ok M r m) (hw : M ≤ 2^w)
    {s : State} (hs : Same r m s) (hv : Valid w s) {p i} (hc : At p s.pc (test x y i)) :
    ∃ a, Path M p w s a (tests x y) ∧
      a.pc = (if x.val r m ≤ y.val r m then i else s.pc+tests x y) ∧ Same r m a := by
  unfold test at hc
  obtain ⟨a,pa,ea,sa,va,vb⟩ := paired hx hy hw hs hv hc.left
  have fetch := hc.right.one
  rw [← ea] at fetch
  have ph := pa.join (Path.step fetch trivial)
  rw [exec,va,vb,ea,Nat.add_assoc] at ph
  exact ⟨_,ph,rfl,sa.branch _⟩

theorem goto {M w p s i r m} (hs : Same r m s) (hc : At p s.pc [jump i]) :
    ∃ a, Path M p w s a 1 ∧ a.pc = i ∧ Same r m a := by
  have ph : Path M p w s (exec w s (jump i)) 1 := Path.step hc.one trivial
  rw [jump,exec,ite_eq_left (Nat.le_refl _)] at ph
  exact ⟨_,ph,rfl,hs.branch _⟩

theorem assigned {x : Exp} {M w r m}
    (hx : x.ok M r m) (hw : M ≤ 2^w)
    {s : State} (hs : Same r m s) (hv : Valid w s) {p i}
    (hc : At p s.pc (Cmd.code s.pc (.set i x))) :
    ∃ a, Path M p w s a (Cmd.cost (.set i x)) ∧
      a.pc = s.pc+Cmd.cost (.set i x) ∧ Same (put r i (x.val r m)) m a := by
  rw [Cmd.code] at hc
  obtain ⟨a,pa,ea,sa,_,va⟩ := Exp.compile hx hw hs hv hc.left
  have fetch := hc.right.one
  rw [← ea] at fetch
  have ph := pa.join (Path.step fetch trivial)
  rw [copy_eq (pa.valid hv),va,ea,Nat.add_assoc] at ph
  exact ⟨_,ph,rfl,sa.dest _ _ _⟩

theorem wrote {x y : Exp} {M w r m}
    (hx : x.ok M r m) (hb : x.val r m < M) (hy : y.ok M r m) (hw : M ≤ 2^w)
    {s : State} (hs : Same r m s) (hv : Valid w s) {p}
    (hc : At p s.pc (Cmd.code s.pc (.write x y))) :
    ∃ a, Path M p w s a (Cmd.cost (.write x y)) ∧
      a.pc = s.pc+Cmd.cost (.write x y) ∧ Same r (put m (x.val r m) (y.val r m)) a := by
  rw [Cmd.code] at hc
  obtain ⟨a,pa,ea,sa,va,vb⟩ := paired hx hy hw hs hv hc.left
  have fetch := hc.right.one
  rw [← ea] at fetch
  have ph := pa.join (Path.step fetch (show a.reg (temp 0) < M by omega))
  rw [exec,va,vb,ea,Nat.add_assoc,sa.2] at ph
  exact ⟨_,ph,rfl,sa.1,rfl⟩

end RangeMode.Machine
