module

public import RangeMode.ConcretePass

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def refresh (e : Exp) :=
  set 10 (K 0) ;;ₘ loop (R 10) (R 0)
    (write (K 48 * R 0 + R 10) e ;;ₘ set 10 (R 10 + K 1))

theorem refresh_spec {A xs : List Nat} {r m : Tape} {e : Exp}
    (h : Raw A m) (hx : xs.length = A.length)
    (hn : r 0 = A.length) (hp : 0 < A.length)
    (he : ∀ i (hi : i < xs.length), ∀ a b : Tape,
      a 0 = A.length → a 10 = i → (∀ j, baseOut A.length ≤ j → b j = m j) →
      Good (cap A.length) a b e xs[i]) :
    ∃ u v, Keep 10 r u ∧ Raw A v ∧ Seg (baseIn A.length) xs v ∧
      Exec (cap A.length) (refresh e) r m u v (2+3*A.length) := by
  let I := fun i a b => Keep 10 r a ∧ a 10 = i ∧ Raw A b ∧
    (∀ j, baseOut A.length ≤ j → b j = m j) ∧ Seg (baseIn A.length) (xs.take i) b
  have init : I 0 (put r 10 0) m :=
    ⟨(Keep.self _ _).edit _ _,by simp [put],h,fun _ _ => rfl,by simp; exact Seg.nil _ _⟩
  have step : ∀ i, 0 ≤ i → i < A.length → ∀ a b, I i a b →
      ∃ u v, I (i+1) u v ∧ Exec (cap A.length)
        (write (K 48 * R 0 + R 10) e ;;ₘ set 10 (R 10 + K 1)) a b u v 2 := by
    intro i _ hi a b ha
    obtain ⟨ka,ea,hb,kg,sb⟩ := ha
    have h0 := (ka.eq 0).trans hn
    have hi' : i < xs.length := by omega
    let v := put b (baseIn A.length+i) xs[i]
    have kv : Keep A.length b v := (Keep.self b _).edit _ _ (by unfold baseIn; omega)
    have kv' : ∀ j, baseOut A.length ≤ j → v j = m j := by
      intro j hj
      dsimp [v]
      rw [put,ite_eq_right (by unfold baseOut at hj; unfold baseIn; omega),kg j hj]
    have hv : Seg (baseIn A.length) (xs.take (i+1)) v := by
      rw [List.take_succ_eq_append_getElem hi']
      have he' := sb.snoc xs[i]
      rw [List.length_take,Nat.min_eq_left (by omega)] at he'
      exact he'
    refine ⟨put a 10 (i+1),v,⟨ka.edit 10 _,by simp [put],hb.keep kv (Nat.le_refl _),kv',hv⟩,
      .seq (store (i := baseIn A.length+i) (z := xs[i])
        ⟨?_,?_,he i hi' a b h0 ea kg⟩) (assign ?_)⟩
    all_goals unfold cap; try unfold baseIn
    all_goals first | omega | (msimp <;> omega)
  obtain ⟨u,v,⟨ku,_,hv,_,sv⟩,ev⟩ := repeatTo (x := R 10) (y := R 0)
    I (Nat.zero_le A.length) (fun _ _ _ _ _ ha =>
      ⟨⟨trivial,ha.2.1⟩,⟨trivial,(ha.1.eq 0).trans hn⟩⟩) step init
  rw [List.take_of_length_le (Nat.le_of_eq hx)] at sv
  refine ⟨u,v,ku,hv,sv,(Exec.seq (assign (z := 0) ?_) ev).le (by omega)⟩
  unfold cap; msimp <;> omega

end RangeMode.Concrete
