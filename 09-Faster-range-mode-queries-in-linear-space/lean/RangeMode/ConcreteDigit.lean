module

public import RangeMode.ConcreteRefresh

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def radixStep :=
  set 9 (K 0) ;;ₘ pass true ;;ₘ pass false ;;ₘ
  refresh (W (draft (R 10))) ;;ₘ set 8 (R 8 + K 1)

theorem radix_step {A : List Nat} {r m : Tape} {d : Nat} {xs : List Nat}
    (h : Raw A m) (o : Order A d xs) (hx : Seg (baseIn A.length) xs m)
    (hn : r 0 = A.length) (hd : r 8 = d)
    (hp : 0 < A.length) (hb : d < 40*A.length) :
    ∃ u v, Keep 8 r u ∧ Raw A v ∧ u 8 = d+1 ∧ Seg (baseIn A.length) (distribute A d xs) v ∧
      Exec (cap A.length) radixStep r m u v (8+13*A.length) := by
  let s := put r 9 0
  have ks : Keep 9 r s := (Keep.self _ _).edit _ _
  have hs : s 9 = ([] : List Nat).length := by simp [s,put]
  obtain ⟨a,b,ka,kb,ea,sb,eb⟩ := pass_spec h o hx (r := s) hn hd hs (Seg.nil _ _)
    (Nat.zero_le _) hp true
  simp only [List.nil_append] at ea sb
  have ha := ks.chain ka
  have hb' := h.keep kb (by unfold baseOut; omega)
  have hx' := hx.keep kb (by rw [o.len]; unfold baseIn baseOut; omega)
  obtain ⟨c,f,kc,kf,_,hf,ef⟩ := pass_spec hb' o hx' ((ha.eq 0).trans hn)
    ((ha.eq 8).trans hd) ea sb
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq o.len)) hp false
  have kr := ha.chain kc
  have hv := hb'.keep kf (by unfold baseOut; omega)
  change Seg (baseOut A.length) (distribute A d xs) f at hf
  obtain ⟨w,v,kw,hw,sw,ew⟩ := refresh_spec (e := W (draft (R 10))) hv o.next.len
    ((kr.eq 0).trans hn) hp (by
      intro i hi p q h0 h10 hkeep
      have hi' := Nat.lt_of_lt_of_eq hi o.next.len
      have he := (hkeep (baseOut A.length+i) (by omega)).trans (hf _ hi)
      unfold baseOut at he
      unfold cap draft
      msimp <;> omega)
  have k := kr.chain kw
  have he8 := (k.eq 8).trans hd
  refine ⟨put w 8 (d+1),v,(k.short (by decide : 8 ≤ 9)).edit 8 _,hw,by simp [put],sw,
    (Exec.seq (assign (z := 0) ?_) (eb.seq (ef.seq (ew.seq (assign ?_))))).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
