module

public import RangeMode.ConcreteTests

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def improve := set 12 (W (R 14)) ;;ₘ set 13 (R 13 + K 1)

def advance := set 14 (R 14 + K 1)

def scanLoop (fwd : Bool) :=
  loop (R 14) (R 15) (branch fwd improve advance)

structure ScanState (n x z q : Nat) (b : Best) (r : Tape) : Prop where
  len : r 0 = n
  key : r 12 = b.key
  count : r 13 = b.freq
  index : r 14 = x
  stop : r 15 = z
  bound : r 16 = q

theorem lift_step {A : List Nat} {m : Tape}
    (hm : Positions.Correct A (occ A.length m))
    {fwd : Bool} {x z q value fuel : Nat}
    (hz : x < z) (hn : z ≤ A.length) (hv : value ≤ A.length)
    (ht : ∀ i, OccTest fwd (occ A.length m) q x i = true ↔ i < value)
    {r b} (hr : ScanState A.length x z q b r) (hc : b.freq ≤ A.length)
    (hf : value ≤ b.freq + fuel) :
    let w := liftAt (OccTest fwd (occ A.length m) q x) ((occ A.length m).item x) fuel b
    ∃ u, Keep 12 r u ∧ ScanState A.length (x+1) z q w.val u ∧
      ∀ a k, Exec (cap A.length) (scanLoop fwd) u m a m k →
        Exec (cap A.length) (scanLoop fwd) r m a m (20+w.time+k) := by
  induction fuel generalizing r b with
  | zero =>
    have hx := hr.index
    have hw := hr.stop
    have h := ht b.freq
    have hp : OccTest fwd (occ A.length m) q x b.freq ≠ true := fun hq => Nat.not_lt.mpr hf (h.mp hq)
    refine ⟨put r 14 (x+1),(Keep.self r 12).edit _ _,
      ⟨hr.len,hr.key,hr.count,by simp [put],hr.stop,hr.bound⟩,?_⟩
    intro a k ha
    have he : Exec (cap A.length) advance r m (put r 14 (x+1)) m 1 :=
      assign (by unfold cap; msimp <;> omega)
    have hb := use_branch fwd hm hr.len hr.index hr.count hr.bound
      (by omega) hc (yes := improve) (no := advance) (by rw [ite_eq_right hp]; exact he :
        Exec _ _ _ _ (put r 14 (x+1)) m 1)
    exact (again (by msimp <;> omega) hb ha).le (by omega)
  | succ fuel ih =>
    have hx := hr.index
    have hw := hr.stop
    have hb := hr.count
    simp only [liftAt]
    split
    · rename_i hp
      have ht' := (ht _).mp hp
      let v := put (put r 12 (m x)) 13 (b.freq+1)
      have hv' : ScanState A.length x z q ⟨m x,b.freq+1⟩ v :=
        ⟨hr.len,by simp [v,put],by simp [v,put],hr.index,hr.stop,hr.bound⟩
      obtain ⟨u,ku,su,hu⟩ := ih hv' (by dsimp; omega) (by dsimp; omega)
      have kv : Keep 12 r v := ((Keep.self r 12).edit 12 _).edit 13 _
      refine ⟨u,kv.chain ku,su,?_⟩
      intro a k ha
      have he : Exec (cap A.length) improve r m v m (1+1) := by
        refine Exec.seq (assign (z := m x) ?_) (assign ?_)
        all_goals unfold cap; msimp <;> omega
      have hh := use_branch fwd hm hr.len hr.index hr.count hr.bound
        (by omega) hc (yes := improve) (no := advance)
        (by rw [ite_eq_left hp]; exact he : Exec _ _ _ _ v m (1+1))
      apply (again (by msimp <;> omega) hh (hu a k ha)).le
      dsimp [Work.charge,occ]
      omega
    · rename_i hp
      refine ⟨put r 14 (x+1),(Keep.self r 12).edit _ _,
        ⟨hr.len,hr.key,hr.count,by simp [put],hr.stop,hr.bound⟩,?_⟩
      intro a k ha
      have he : Exec (cap A.length) advance r m (put r 14 (x+1)) m 1 :=
        assign (by unfold cap; msimp <;> omega)
      have hh := use_branch fwd hm hr.len hr.index hr.count hr.bound
        (by omega) hc (yes := improve) (no := advance)
        (by rw [ite_eq_right hp]; exact he : Exec _ _ _ _ (put r 14 (x+1)) m 1)
      exact (again (by msimp <;> omega) hh ha).le (by omega)

end RangeMode.Concrete
