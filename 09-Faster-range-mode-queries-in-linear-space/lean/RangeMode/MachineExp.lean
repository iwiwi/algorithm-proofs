module

public import RangeMode.MachineLang

@[expose] public section

namespace RangeMode.Machine
open RAM

theorem Path.valid {M p w s b t} (h : Path M p w s b t) (v : Valid w s) : Valid w b := by
  rw [← h.sound.1]
  exact run_valid v _

def Earlier (k : Nat) (s a : State) : Prop :=
  ∀ j, j < k → a.reg (temp j) = s.reg (temp j)

theorem aux_put (s : State) (pc k x : Nat) :
    Earlier k s ⟨pc, put s.reg (temp k) x,s.mem⟩ :=
  fun j hj => by simp [put,temp_ne hj]

theorem Exp.compile {e : Exp} {M w r m} (ho : e.ok M r m) (hw : M ≤ 2^w)
    {s : State} (hs : Same r m s) (hv : Valid w s) {k p} (hc : At p s.pc (e.code k)) :
    ∃ a, Path M p w s a (e.code k).length ∧ a.pc = s.pc+(e.code k).length ∧
        Same r m a ∧ Earlier k s a ∧ a.reg (temp k) = e.val r m := by
  induction e generalizing s k with
  | lit x =>
    have h : x < M := ho
    have path : Path M p w s (exec w s (.const (temp k) x)) 1 :=
      Path.step hc.one trivial
    rw [exec,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h hw)] at path
    exact ⟨_,path,rfl,hs.aux _ _ _,aux_put _ _ _ _,by simp [put,val]⟩
  | reg i =>
    have path : Path M p w s (exec w s (copy (temp k) (user i))) 1 :=
      Path.step hc.one trivial
    rw [copy_eq hv] at path
    exact ⟨_,path,rfl,hs.aux _ _ _,aux_put _ _ _ _,by simp [put,val,hs.1]⟩
  | read x ih =>
    rw [ok] at ho
    rw [code] at hc ⊢
    obtain ⟨a,pa,ea,sa,ra,va⟩ := ih ho.1 hs hv hc.left
    have fetch := hc.right.one
    rw [← ea] at fetch
    have av : a.reg (temp k) < M := by rw [va]; exact ho.2
    have ph := pa.join (Path.step fetch av)
    rw [exec,va] at ph
    simp only [List.length_append,List.length_cons,List.length_nil]
    refine ⟨_,ph,by dsimp; omega,sa.aux _ _ _,?_,by simp [put,sa.2,val]⟩
    intro j hj
    simp only [put,ite_eq_right (temp_ne hj),ra _ hj]
  | «calc» b x y ix iy =>
    rw [ok] at ho
    rw [code] at hc ⊢
    obtain ⟨a,pa,ea,sa,ra,va⟩ := ix ho.1 hs hv hc.left
    have rest := hc.right
    rw [← ea] at rest
    obtain ⟨d,pd,ed,sd,rd,vd⟩ := iy ho.2.1 sa (pa.valid hv) rest.left
    have fetch := rest.right.one
    rw [← ed] at fetch
    have ph := pa.join (pd.join (Path.step fetch trivial))
    have ht : x.val r m < 2^w := by rw [← va]; exact (pa.valid hv).1 _
    rw [exec,rd k (by omega),va,vd,Bin.sound ho.2.2 hw ht] at ph
    simp only [List.length_append,List.length_cons,List.length_nil]
    refine ⟨_,ph,by dsimp; omega,sd.aux _ _ _,?_,by simp [put,val]⟩
    intro j hj
    simp only [put,ite_eq_right (temp_ne hj),rd _ (show j < k+1 by omega),ra _ hj]

end RangeMode.Machine
