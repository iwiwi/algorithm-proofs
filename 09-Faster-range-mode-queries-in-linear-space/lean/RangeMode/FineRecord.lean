module

public import RangeMode.FineCert

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def save := cond (K 2*R 6) (R 13) skip (write (R 9+R 13) (R 14))
def inc := save ;;ₘ bigger ;;ₘ set 14 (R 14+K 1)
def sweep := loop (R 14) (R 0) inc

variable {A : List Nat} {s B j p : Nat} {m r : Tape}

theorem save_spec (h : Filled A s p B j m) (hj : j<A.length)
    (hp : p+2*B≤12*A.length) (h6 : r 6=B) (h9 : r 9=p)
    (h13 : r 13=peak A s j) (h14 : r 14=j) :
    ∃ v, Keep p m v ∧ Filled A s p B (j+1) v ∧
      Exec (cap A.length) save r m r v 2 := by
  by_cases ht : 2*B≤peak A s j
  · exact ⟨m,Keep.self _ _,advance h hj (fun _ _ => rfl) (by omega),
      (takeYes (by unfold cap; msimp <;> omega) .skip).le (by decide)⟩
  let v := put m (p+peak A s j) j
  refine ⟨v,(Keep.self _ _).edit _ _ (by omega),advance h hj ?_ ?_,
    takeNo ?_ (store (z:=j) (i:=p+peak A s j) ?_)⟩
  · intro f hf; simp [v,put,Nat.ne_of_lt hf]
  · intro; simp [v,put]
  all_goals unfold cap; msimp <;> omega

structure Running (A : List Nat) (s p B : Nat) (r m : Tape) (j : Nat) (u v : Tape) : Prop where
  kr : Keep 13 r u
  km : Keep p m v
  fill : Filled A s p B j v
  h13 : u 13=peak A s j
  h14 : u 14=j
  h16 : u 16=s

theorem sweep_spec (hp : 5*A.length≤p) (hb : p+2*B≤12*A.length)
    (hm : Positions.Correct A (occ A.length m))
    (h0 : r 0=A.length) (h6 : r 6=B) (h9 : r 9=p)
    (h13 : r 13=0) (h14 : r 14=0) (h16 : r 16=s) :
    ∃ u v, Running A s p B r m A.length u v ∧
      Exec (cap A.length) sweep r m u v (1+8*A.length) := by
  have start : Running A s p B r m 0 r m := by
    have he := empty_peak A (Nat.zero_le s)
    exact ⟨Keep.self _ _,Keep.self _ _,fun f _ hf => (by omega),h13.trans he.symm,h14,h16⟩
  have step : ∀ j, 0≤j → j<A.length → ∀ a b, Running A s p B r m j a b →
      ∃ u v, Running A s p B r m (j+1) u v ∧ Exec (cap A.length) inc a b u v 7 := by
    intro j _ hj a b h
    obtain ⟨v,kv,hv,ev⟩ := save_spec h.fill hj hb ((h.kr.eq 6).trans h6)
      ((h.kr.eq 9).trans h9) h.h13 h.h14
    have k := h.km.chain kv (Nat.le_refl _)
    obtain ⟨u,ku,hu,hj',hs',eu⟩ := bigger_spec (pos_keep hm k hp) hj
      ((h.kr.eq 0).trans h0) h.h14 h.h16 h.h13
    have hu' := hj'.trans h.h14
    refine ⟨put u 14 (j+1),v,⟨(h.kr.chain ku).edit _ _,k,hv,hu,by simp [put],hs'.trans h.h16⟩,
      ev.seq (eu.seq (assign ?_))⟩
    unfold cap; msimp <;> omega
  obtain ⟨u,v,h,e⟩ := repeatTo (x:=R 14) (y:=R 0) (Running A s p B r m)
    (Nat.zero_le A.length) (fun _ _ _ _ _ h =>
      ⟨⟨trivial,h.h14⟩,⟨trivial,(h.kr.eq 0).trans h0⟩⟩) step start
  exact ⟨u,v,h,e.le (by omega)⟩

end RangeMode.Fine
