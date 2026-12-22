module

public import RangeMode.ConcreteDigit

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def radix :=
  refresh (R 10) ;;ₘ set 8 (K 0) ;;ₘ loop (R 8) (K 20 * R 4) radixStep

structure Sorted (A xs : List Nat) (m : Tape) : Prop where
  raw : Raw A m
  map : Seg (baseIn A.length) xs m
  perm : xs.Perm (List.range A.length)
  lt : xs.Pairwise (Before (Positions.key A))

theorem Sorted.len {A xs m} (h : Sorted A xs m) : xs.length = A.length :=
  h.perm.length_eq.trans List.length_range

theorem Sorted.bound {A xs m} (h : Sorted A xs m) {i} (hi : i ∈ xs) : i < A.length :=
  List.mem_range.mp (h.perm.mem_iff.mp hi)

theorem sort_time {n g b L} (h : Linear.Scale n g b L) :
    2+3*n + (1+(1+(20*L-0)*(1+(8+13*n)))) ≤ 1000*(n*2^g) := by
  have hp := h.hn
  have hs := Nat.le_mul_of_pos_right n (Nat.pow_pos (by decide : 0 < 2) (n := g))
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 h.wide)
    (show 1+(8+13*n) ≤ 22*n by omega)
  have he : 20*(2*2^g)*(22*n) = 880*(n*2^g) := by grind
  rw [Nat.sub_zero]
  omega

theorem radix_spec {A : List Nat} {g b L : Nat} {r m : Tape}
    (h : Linear.Scale A.length g b L) (hr : Params A.length g b L r)
    (keys : ∀ x ∈ A, x < 2^(20*L)) (hm : Raw A m) :
    ∃ u v xs, Keep 8 r u ∧ Sorted A xs v ∧
      Exec (cap A.length) radix r m u v (1000*(A.length*2^g)) := by
  obtain ⟨a,b,ka,hb,sb,eb⟩ := refresh_spec (e := R 10) hm List.length_range hr.1 h.hn
    (fun _ hi _ _ _ h10 _ => ⟨trivial,h10.trans (List.getElem_range hi).symm⟩)
  let I := fun d u v => Keep 8 r u ∧ Raw A v ∧ u 8 = d ∧
    ∃ xs, Order A d xs ∧ Seg (baseIn A.length) xs v
  have init : I 0 (put a 8 0) b :=
    ⟨(ka.short (by decide : 8 ≤ 10)).edit 8 _,hb,by simp [put],_,initial_order A,sb⟩
  have hn := h.hn
  have hs := h.small
  have guard : ∀ d, 0 ≤ d → d ≤ 20*L → ∀ u v, I d u v →
      Good (cap A.length) u v (R 8) d ∧ Good (cap A.length) u v (K 20*R 4) (20*L) := by
    intro d _ _ u v hu
    have h4 := (hu.1.eq 4).trans hr.2.1
    refine ⟨⟨trivial,hu.2.2.1⟩,?_⟩
    unfold cap; msimp <;> omega
  have step : ∀ d, 0 ≤ d → d < 20*L → ∀ u v, I d u v →
      ∃ p q, I (d+1) p q ∧ Exec (cap A.length) radixStep u v p q (8+13*A.length) := by
    intro d _ hd u v hu
    obtain ⟨ku,hv,he,xs,o,sv⟩ := hu
    obtain ⟨p,q,kp,hq,ep,sq,eqn⟩ := radix_step hv o sv ((ku.eq 0).trans hr.1)
      he hn (by omega)
    exact ⟨p,q,⟨ku.chain kp,hq,ep,_,o.next,sq⟩,eqn⟩
  obtain ⟨u,v,⟨ku,hv,_,xs,o,sv⟩,eu⟩ := repeatTo I (Nat.zero_le _) guard step init
  refine ⟨u,v,xs,ku,⟨hv,sv,o.perm,o.full keys⟩,
    (eb.seq (Exec.seq (assign (z := 0) ?_) eu)).le (sort_time h)⟩
  unfold cap; msimp <;> omega

end RangeMode.Concrete
