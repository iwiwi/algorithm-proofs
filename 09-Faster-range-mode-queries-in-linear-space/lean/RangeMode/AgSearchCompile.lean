module

public import RangeMode.AgSearchLoop

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor.Task

variable {q : Program} {c : Nat}

theorem header : Know ((start q c).replace lastMem) (fun i => kept i.n) :=
  (Know.lit 16384 (e:=(start q c).replace lastMem) (fun i =>
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ i.pos) i.valid.1.header)).mul
      (Know.reg _ 0 Nat.zero_lt_one) (fun i => i.valid.1.header)

def delivered (i : Task q c) := overlay i.capacity i.lastMem (Positions.key i.A)

theorem installed (i : Task q c) (p : State) (hr : p.reg 0=kept i.n)
    (hm : p.mem=i.delivered) :
    ReadyIndex q i.A (p.reg 0) (retained p (p.reg 0)) i.t := by
  have hh : retained p (p.reg 0)=trialImage i.n i.first := by
    funext k
    rw [retained,hr,hm]
    split
    · rename_i hk
      have hc : k<i.capacity :=
        Nat.lt_trans (Nat.lt_of_lt_of_le hk (Nat.le_add_left ..)) i.offEnd
      rw [delivered,overlay,ite_eq_left hc,lastMem,paint,ite_eq_left (by omega),Nat.sub_zero]
    rename_i hk
    exact (candidate_pad _ _ _ _ (Nat.le_of_not_gt hk)).symm
  rw [hh,hr]; exact i.valid

theorem compile (q : Program) {c : Nat} (hc : 0<c) :
    ∃ (b : Block) (C : Nat), ∀ (i : Task q c), ∃ u,
      Goes ((start q c).a i) b (input [i.n]) (Positions.key i.A) u i.delivered
        (C*(bill q c i.n+1)) ∧ u 0=kept i.n := by
  have hp : Names (start q c).d 1 id := fun _ hj => hj
  obtain ⟨p,C,hp'⟩ := program hc 1 id hp
  obtain ⟨r,D,hr⟩ := header 1 id hp
  refine ⟨p.seq (r.seq (Block.mov 0 1)),C+(D+1),?_⟩
  intro i
  have hs : Ready (start q c) i (input [i.n] ∘ id) (Positions.key i.A) :=
    ⟨EqTo.refl _ _,EqTo.refl _ _⟩
  have hv := valid_pre i.legal.1 i.legal.2
  obtain ⟨w,hw,he⟩ := hp' i _ _ hs hv
  obtain ⟨z,hz,_,hl⟩ := hr i _ _ (hs.after lastMem hp he) (hw.valid hv)
  refine ⟨_,(hw.seq (hz.seq (Goes.mov 0 1))).le ?_,?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add_left (by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  simp [put,hl]

end Monitor.Task

end RangeMode.AG
