module

public import RangeMode.ConcreteImage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def bitLoop (j k z : Nat) :=
  loop (R k) (R z + K 1) (set j (R j + K 1) ;;ₘ set k (R k + R k))

def bits (j k z : Nat) := set j (K 0) ;;ₘ set k (K 1) ;;ₘ bitLoop j k z

theorem bitLoop_spec {n x j k z d e : Nat} {r m : Tape} (hn : 0 < n)
    (hx : 0 < x) (hb : x ≤ 2*n)
    (hz : z < j) (hj : j ≠ k) (hk : z < k)
    (h0 : r z = x) (h1 : r j = e) (h2 : r k = 2^e)
    (hd : e+d = x.log2+1) :
    ∃ u, Keep (min j k) r u ∧ u j = x.log2+1 ∧ u k = 2^(x.log2+1) ∧
      Exec (cap n) (bitLoop j k z) r m u m (1+3*d) := by
  induction d generalizing r e with
  | zero =>
    have ht : x < 2^(x.log2+1) := Nat.lt_log2_self
    have he : e = x.log2+1 := by omega
    rw [he] at h1 h2
    exact ⟨r,Keep.self _ _,h1,h2,last (by unfold cap; msimp <;> omega)⟩
  | succ d ih =>
    have he : e ≤ x.log2 := by omega
    have hle := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
      (Nat.log2_self_le (Nat.ne_of_gt hx))
    have hef : e < 2^e := Nat.lt_two_pow_self
    let a := put (put r j (e+1)) k (2^(e+1))
    have ha : Keep (min j k) r a :=
      ((Keep.self r _).edit j _ (Nat.min_le_left _ _)).edit k _ (Nat.min_le_right _ _)
    have h1' : a j = e+1 := by simp [a,put,hj]
    have h2' : a k = 2^(e+1) := by simp [a,put]
    obtain ⟨u,ku,hu,hv,eu⟩ := ih ((ha z (by omega)).trans h0) h1' h2' (by omega)
    refine ⟨u,ha.chain ku (Nat.le_refl _),hu,hv,(again ?_
      (Exec.seq (assign (z := e+1) ?_) (assign (z := 2^(e+1)) ?_)) eu).le (by omega)⟩
    all_goals have hkj := Ne.symm hj
    all_goals unfold cap; msimp <;> try rw [Nat.pow_succ]
    all_goals omega

theorem bits_spec {n x j k z : Nat} {r m : Tape} (hn : 0 < n)
    (hx : 0 < x) (hb : x ≤ 2*n)
    (hz : z < j) (hj : j ≠ k) (hk : z < k) (h0 : r z = x) :
    ∃ u, Keep (min j k) r u ∧ u j = x.log2+1 ∧ u k = 2^(x.log2+1) ∧
      Exec (cap n) (bits j k z) r m u m (3+3*(x.log2+1)) := by
  let a := put (put r j 0) k 1
  have ha : Keep (min j k) r a :=
    ((Keep.self r _).edit j _ (Nat.min_le_left _ _)).edit k _ (Nat.min_le_right _ _)
  have h1 : a j = 0 := by simp [a,put,hj]
  have h2 : a k = 2^0 := by simp [a,put]
  obtain ⟨u,ku,hu,hv,eu⟩ := bitLoop_spec (m := m) hn hx hb hz hj hk
    ((ha z (by omega)).trans h0) h1 h2 (Nat.zero_add _)
  refine ⟨u,ha.chain ku (Nat.le_refl _),hu,hv,(Exec.seq (assign (z := 0) ?_)
    (.seq (assign (z := 1) ?_) eu)).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
