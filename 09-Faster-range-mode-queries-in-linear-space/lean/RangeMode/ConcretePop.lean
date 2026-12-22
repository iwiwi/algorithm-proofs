module

public import RangeMode.ConcreteImage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def countBits :=
  loop (K 0) (R 21)
    (set 19 (R 19 + R 20 % K 2) ;;ₘ set 20 (R 20 / K 2) ;;ₘ set 21 (R 21 - K 1))

theorem countBits_spec {n a x k : Nat} {r m : Tape} (hn : 0 < n) (hx : x ≤ 2*n)
    (hb : a+k ≤ 10*n) (h1 : r 19 = a) (h2 : r 20 = x) (h3 : r 21 = k) :
    ∃ u, Keep 19 r u ∧ u 19 = a+(Unary.pop k x).val ∧
      Exec (cap n) countBits r m u m (1+4*k) := by
  unfold cap
  induction k generalizing a x r with
  | zero =>
    exact ⟨r,Keep.self _ _,h1,last (by msimp <;> omega)⟩
  | succ k ih =>
    let v := put (put (put r 19 (a+x%2)) 20 (x/2)) 21 k
    have hv : Keep 19 r v := (((Keep.self r 19).edit 19 _).edit 20 _).edit 21 _
    have h1' : v 19 = a+x%2 := by simp [v,put]
    have h2' : v 20 = x/2 := by simp [v,put]
    have h3' : v 21 = k := by simp [v,put]
    obtain ⟨u,ku,hu,eu⟩ := ih (by omega) (by omega) h1' h2' h3'
    refine ⟨u,hv.chain ku,by rw [Unary.pop,hu,Nat.add_assoc],?_⟩
    refine (again (by msimp <;> omega)
      (.seq (assign (z := a+x%2) ?_) (.seq (assign (z := x/2) ?_) (assign ?_))) eu).le
      (by omega)
    all_goals msimp <;> omega

end RangeMode.Concrete
