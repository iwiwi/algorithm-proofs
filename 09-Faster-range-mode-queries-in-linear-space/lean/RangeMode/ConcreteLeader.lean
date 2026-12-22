module

public import RangeMode.ConcreteHeavy

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def leader (A : List Nat) (g b i j d : Nat) : Best :=
  let k := Directory.champion (scores A g b i j) d
  ⟨sample A (2^g) k,scores A g b i j k⟩

def update (r : Tape) (b : Best) := put (put r 12 b.key) 13 b.freq

theorem updated (r : Tape) (b : Best) : Keep 12 r (update r b) ∧ Holds b (update r b) :=
  ⟨((Keep.self r 12).edit 12 _).edit 13 _, by simp [Holds,update,put]⟩

theorem bestPut {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Prefix A (2^g) (2^b) m)
    (hij : i ≤ j) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r)
    {e : Exp} {k} (hk : k < 2^b) (he : Good (cap A.length) r m e k)
    (he' : ∀ x, Good (cap A.length) (put r 12 x) m e k) :
    Exec (cap A.length) (putBest e) r m
      (update r ⟨sample A (2^g) k,scores A g b i j k⟩) m 2 :=
  .seq (assign (goodScore h hm hij hj ha hk he).2)
    (assign (goodScore h hm hij hj (ha.keep ((Keep.self r 12).edit 12 _)) hk (he' _)).1)

theorem high_step {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Prefix A (2^g) (2^b) m)
    (hij : i ≤ j) (hj : j < 2^g)
    {r : Tape} (ha : Aligned A.length g b L i j r)
    {k} (hk : k < 2^b) (hr : r 14 = k) (hb : Holds (leader A g b i j k) r) :
    ∃ u, Keep 12 r u ∧ Holds (leader A g b i j (k+1)) u ∧ u 14 = k+1 ∧
      Exec (cap A.length) highStep r m u m 4 := by
  have hn := (h.small).2.1
  have h0 := h.hn
  have he : Good (cap A.length) r m (R 14) k := ⟨trivial,hr⟩
  have hs := (goodScore h hm hij hj ha hk he).1
  have ht := hb.2
  unfold leader at hb ht ⊢
  dsimp only at ht
  rw [Directory.champion]
  dsimp only
  split
  · rename_i hg
    let win : Best := ⟨sample A (2^g) k,scores A g b i j k⟩
    let v := update r win
    have hv : v 14 = k := hr
    have ev : Exec (cap A.length) (putBest (R 14)) r m v m 2 :=
      bestPut h hm hij hj ha hk he (fun _ => ⟨trivial,hr⟩)
    have es : Exec (cap A.length) (set 14 (R 14 + K 1)) v m (put v 14 (k+1)) m 1 :=
      assign (by unfold cap; msimp <;> omega)
    have hc : LTtest (cap A.length) r m (R 13) (scoreExp (R 14)) :=
      ⟨trivial,hs.1,by rw [hs.2]; exact Nat.lt_of_le_of_lt (Nat.le_of_eq ht) hg⟩
    exact ⟨put v 14 (k+1),(updated r win).1.edit 14 _,⟨(updated r win).2.1,(updated r win).2.2⟩,
      by simp [put],.seq (takeNo hc ev) es⟩
  · rename_i hg
    have es : Exec (cap A.length) (set 14 (R 14 + K 1)) r m (put r 14 (k+1)) m 1 :=
      assign (by unfold cap; msimp <;> omega)
    have hc : LEtest (cap A.length) r m (scoreExp (R 14)) (R 13) :=
      ⟨hs.1,trivial,by rw [hs.2]; exact Nat.le_trans (Nat.le_of_not_gt hg) (Nat.le_of_eq ht.symm)⟩
    exact ⟨put r 14 (k+1),(Keep.self r 12).edit 14 _,⟨hb.1,hb.2⟩,by simp [put],
      (Exec.seq (takeYes hc .skip) es).le (by decide)⟩

end RangeMode.Concrete
