module
public import Planar.HWalk

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

variable {K i j k m n : Nat} {s t u : Store} {p : Cmd}

theorem Exec.bounds (h : Exec K p s i t j m) :
    Fits K s ∧ i ≤ K ∧ Fits K t ∧ j ≤ K ∧ 0 < m := by
  induction h with
  | op f a b c =>
    refine ⟨a.pre,a.addr,b,c,?_⟩
    cases f <;> simp [Store.fee] <;> omega
  | seq _ _ a b | yes _ _ _ a b | no _ _ _ a b | leaf _ _ _ a b
  | one _ _ _ _ _ a _ b | two _ _ _ _ _ _ a _ _ b =>
    exact ⟨a.1,a.2.1,b.2.2.1,b.2.2.2.1,by omega⟩
  | both _ _ q a _ => exact ⟨a.1,a.2.1,q.post,q.out,by omega⟩

theorem Exec.unique (a : Exec K p s i t j m) (b : Exec K p s i u k n) :
    t = u ∧ j = k ∧ m = n := by
  induction a generalizing u k n with
  | op => cases b;exact ⟨rfl,rfl,rfl⟩
  | seq _ _ a c =>
    cases b with
    | seq x y =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      exact ⟨rfl,rfl,rfl⟩
  | both _ _ _ a c =>
    cases b with
    | both x y _ =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      exact ⟨rfl,rfl,rfl⟩
  | yes _ g _ a c =>
    cases b with
    | yes x _ y =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      exact ⟨rfl,rfl,rfl⟩
    | no x h _ => obtain ⟨rfl,rfl,rfl⟩ := a x;contradiction
  | no _ g _ a c =>
    cases b with
    | no x _ y =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      exact ⟨rfl,rfl,rfl⟩
    | yes x h _ => obtain ⟨rfl,rfl,rfl⟩ := a x;contradiction
  | leaf _ g _ a c =>
    cases b with
    | leaf x _ y =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      exact ⟨rfl,rfl,rfl⟩
    | one x h _ _ _ | two x h _ _ _ _ => obtain ⟨rfl,rfl,rfl⟩ := a x;omega
  | one _ g _ _ _ a c d =>
    cases b with
    | one x _ y _ z =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      obtain ⟨rfl,rfl,rfl⟩ := d z
      exact ⟨rfl,rfl,rfl⟩
    | leaf x h _ | two x h _ _ _ _ => obtain ⟨rfl,rfl,rfl⟩ := a x;omega
  | two _ g _ _ _ _ a c d e =>
    cases b with
    | two x _ y z _ r =>
      obtain ⟨rfl,rfl,rfl⟩ := a x
      obtain ⟨rfl,rfl,rfl⟩ := c y
      obtain ⟨rfl,rfl,rfl⟩ := d z
      obtain ⟨rfl,rfl,rfl⟩ := e r
      exact ⟨rfl,rfl,rfl⟩
    | leaf x h _ | one x h _ _ _ => obtain ⟨rfl,rfl,rfl⟩ := a x;omega

end Planar.SCPU.Heap
