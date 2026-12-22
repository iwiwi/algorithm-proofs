module

public import RangeMode.AgFrameRead

@[expose] public section

namespace RangeMode.AG
open RAM Machine

theorem spill_set (m : Tape) (d k x : Nat) (xs : List Nat) (hk : k<xs.length) :
    put (spill m d xs) (d+k) x = spill m d (xs.set k x) := by
  funext i
  simp only [put,spill,paint,List.length_set,nth,List.getElem?_set]
  by_cases hi : i=d+k
  · subst i
    simp [hk,show d+k<d+xs.length by omega]
  rw [ite_eq_right hi]
  split
  · rw [ite_eq_right (show k≠i-d by omega)]
  rfl

theorem frame_update {v : Rows} {n j : Nat} (hj : j<n) (m : Tape) (d : Nat) :
    let b := d+1+place n v j
    let prev := spill m d (recode (frame n v j))
    let more := spill prev b (recode (v j))
    put (put more (d+1+j) (place n v j)) d (place n v j+((v j).length+1)) =
      spill m d (recode (frame n v (j+1))) := by
  dsimp only [recode]
  rw [frame_length (Nat.le_of_lt hj),frame_length hj,place_succ,frame_step hj]
  rw [put_spill _ _ _ _ _ (by unfold place; omega),
    put_spill _ _ _ _ _ (by omega)]
  have hi : j<(frame n v j).length := by
    rw [frame_length (Nat.le_of_lt hj)]; unfold place; omega
  rw [spill_cons m d,spill_set _ _ _ _ _ hi,put_spill _ _ _ _ _ (by omega),
    put_put,spill_cons m d,spill_append,List.length_set,frame_length (Nat.le_of_lt hj)]
  rfl

variable {I : Type} {e : Env I} {d n t s : I → Nat} {v : I → List Nat}

theorem RandomList.recodeAccess (h : RandomList e v) (hr : Room e) :
    Access e (fun i => (v i).length+1) (fun i => nth (recode (v i))) (fun _ => 0) := by
  refine ⟨?_⟩
  intro J g f k hf hk hi
  have he := hr.pull hf
  apply Know.casesLE hk (Know.zero g)
  · apply ((h.1.pull hf).cut _).congr
    intro j
    simp [show k j.val=0 by have := j.property; omega,recode,nth]
  have ha := hf.trans (g.on_refines (Subtype.val : Subtype (fun i => 0 < k i) → J))
  apply Know.congr (h.2.get ha ((hk.sub he.one).cut _) (by
    intro j
    have := hi j.val; have := j.property; omega))
  intro j
  have hd : k j.val=k j.val-1+1 := by have := j.property; omega
  conv => rhs; rw [hd]
  rfl

theorem RandomList.emit (h : RandomList e v) (hr : Room e)
    (hw : Word e (fun i => (v i).length+1)) : Emit e v (fun i => (v i).length+1) := by
  intro J g f x hf hp
  have hn := h.1.add hr.one hw
  have hb := hp.region (hn.pull hf)
  exact hb.constant ⟨fun hg => (h.recodeAccess hr).get (hf.trans hg)⟩

theorem zero_list (n : Nat) (j : Nat) : nth (List.replicate n 0) j=0 := by
  simp [nth,List.getElem?_replicate]; split <;> rfl

end RangeMode.AG
