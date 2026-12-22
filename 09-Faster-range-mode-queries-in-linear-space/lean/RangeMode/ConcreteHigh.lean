module

public import RangeMode.ConcreteLeader

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem leader_spec {A : List Nat} {g b L i j}
    (h : Linear.Scale A.length g b L) :
    Interior.TopHeavy A (2^g) (i*2^b) (j*2^b) (leader A g b i j (2^b)) := by
  refine ⟨rfl,?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := covered h x (Nat.lt_of_lt_of_le hx (slice_count_bound _ _ _))
  exact (Directory.champion_spec (d := 2^b) (Nat.pow_pos (by decide)) (scores A g b i j)).2 k hk

theorem high_spec {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Prefix A (2^g) (2^b) m)
    (hij : i ≤ j) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r) :
    ∃ u, Keep 12 r u ∧ Holds (leader A g b i j (2^b)) u ∧
      Exec (cap A.length) high r m u m (4+5*2^b) := by
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  have hz : 0 < cap A.length := Nat.mul_pos (by decide) h.hn
  let v := update r (leader A g b i j 0)
  have ev : Exec (cap A.length) (putBest (K 0)) r m v m 2 :=
    bestPut h hm hij hj ha hb ⟨hz,rfl⟩ (fun _ => ⟨hz,rfl⟩)
  have es : Exec (cap A.length) (set 14 (K 0)) v m (put v 14 0) m 1 := .set hz
  let I := fun k u => Keep 12 r u ∧ Holds (leader A g b i j k) u ∧ u 14 = k
  have hi : I 0 (put v 14 0) := by
    have hs := updated r (leader A g b i j 0)
    exact ⟨hs.1.edit 14 _,⟨hs.2.1,hs.2.2⟩,by simp [put]⟩
  obtain ⟨u,⟨ku,hu,_⟩,eu⟩ := repeatReg (M := cap A.length) (m := m) (x := R 14)
    (y := R 6) (cost := 4) (body := highStep) I (Nat.le_of_lt hb)
    (fun k _ _ a ha' =>
      ⟨⟨trivial,ha'.2.2⟩,⟨trivial,(ha.keep ha'.1).basic.2.2.2.1⟩⟩)
    (fun k _ hk a ha' => by
      obtain ⟨u,ku,hu,eu⟩ := high_step h hm hij hj (ha.keep ha'.1) hk ha'.2.2 ha'.2.1
      exact ⟨u,⟨ha'.1.chain ku,hu,eu.1⟩,eu.2⟩) hi
  exact ⟨u,ku,hu,(ev.seq (es.seq eu)).le (by omega)⟩

end RangeMode.Concrete
