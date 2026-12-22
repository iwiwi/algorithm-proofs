module

public import RangeMode.AgFrameUpdate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {d n j t x y z p : I → Nat}
  {u b : I → Tape} {v : I → Rows} {w : I → List Nat}

/-- Update the directory and then the total payload length. -/
theorem Pad.patch (h : Pad e d n) (hx : Know (e.showing d) x)
    (hy : Know e y) (hz : Know e z)
    (hl : ∀ i, d i≤x i) (hu : ∀ i, x i<e.seen i) (t : I → Nat) :
    Act e (fun i => put (put (e.m i) (x i) (y i)) (d i) (z i)) t := by
  apply (hz.eval t).act
  let f := fun i => put (e.m i) (x i) (y i)
  have hp := h.next z
  have ha := Act.write hp.room ((hx.pull h.fixed).next z) ((hy.next z).eval t)
    (fun i => Nat.le_trans (h.low i) (hl i)) hu
  have hb := hp.safe (u:=f) (fun i a hi => ite_eq_right (by have := hl i; omega))
  apply ha.thenDo
  exact Act.write hb.room (hb.base.pull hb.fixed)
    ((Know.bound (e.replace f) z).eval t) h.low (fun i => Nat.lt_of_le_of_lt (hl i) (hu i))

def frameEnd (d n : I → Nat) (v : I → Rows) (j : I → Nat) :=
  fun i => d i+1+place (n i) (v i) (j i)

def frameMem (m : I → Tape) (d n : I → Nat) (v : I → Rows) :=
  fun i k => spill (m i) (d i) (recode (frame (n i) (v i) k))

theorem Pad.placed (h : Pad e d (fun i => (bundle (n i) (v i)).length+1))
    (hj : ∀ i, j i≤n i) (hprev : ∀ i, e.m i=frameMem u d n v i (j i)) :
    Placed (e.showing (frameEnd d n v j)) d n v j := by
  have hl : ∀ i, d i≤frameEnd d n v j i := fun i => by unfold frameEnd; omega
  have hu : ∀ i, frameEnd d n v j i≤e.seen i := by
    intro i
    have := h.fit i
    rw [bundle,frame_length (Nat.le_refl _)] at this
    have := place_le (n i) (v i) (hj i)
    unfold frameEnd; omega
  refine ⟨h.room.showing hu,h.base.pull (h.room.widen hl hu),?_,?_⟩
  · intro i; change d i+((frame _ _ _).length+1)≤frameEnd d n v j i
    rw [frame_length (hj i)]; unfold frameEnd; omega
  intro i k hk
  change e.m i _=_
  rw [hprev]
  exact spill_take hk

theorem Pad.more (h : Pad e d (fun i => (bundle (n i) (v i)).length+1))
    (hj : ∀ i, j i<n i) (hb : Placed (e.showing (frameEnd d n v j)) d n v j) :
    Pad e (frameEnd d n v j) (fun i => (v i (j i)).length+1) := by
  have hu : ∀ i, frameEnd d n v j i+((v i (j i)).length+1)≤e.seen i := by
    intro i
    have := h.fit i
    rw [bundle,frame_length (Nat.le_refl _)] at this
    have he := place_le (n i) (v i) (hj i)
    rw [place_succ] at he
    unfold frameEnd; omega
  have hr := Buffer.room hb
  have hs := (Buffer.base hb).add hr.one (fun i => Nat.lt_of_lt_of_le
    (by dsimp; have := hu i; unfold frameEnd at this; omega) (h.room.sees i))
  refine ⟨h.room,hs.add (hb.size (fun i => Nat.le_of_lt (hj i))) (h.room.atWord
    (fun i => by have := hu i; unfold frameEnd at this; omega)),?_,hu⟩
  intro i; have := h.low i; unfold frameEnd; omega

theorem Pad.insert (h : Pad e d (fun i => (bundle (n i) (v i)).length+1))
    (hj : ∀ i, j i<n i) (hx : Know (e.showing d) j)
    (hprev : ∀ i, e.m i=frameMem u d n v i (j i))
    (step : Emit (e.showing (frameEnd d n v j)) (fun i => v i (j i)) t) :
    Act e (fun i => frameMem u d n v i (j i+1)) t := by
  have hp := h.placed (fun i => Nat.le_of_lt (hj i)) hprev
  have hd := h.more hj hp
  have ha := step (Refines.refl _) hd
  let y := poured e (frameEnd d n v j) (fun i => v i (j i))
  have hb := hd.used (fun i => v i (j i))
  have hu : ∀ i, d i+1+j i<e.seen i := by
    intro i
    have hy := hd.fit i; have := hj i
    unfold frameEnd place at hy; omega
  have hm : ∀ i, EqTo (d i) (y i) (e.m i) :=
    fun i => spill_prefix (by unfold frameEnd; omega)
  have he : Know (e.showing d) (fun i => d i+1+j i) :=
    (h.base.add h.prefix.one (h.room.atWord (fun i => by have := hu i; omega))).add hx
      (h.room.atWord hu)
  have hr := h.safe hm
  have hk := (hp.size (fun i => Nat.le_of_lt (hj i))).pull hb
  have hl := hd.stored.length.add hr.room.one (h.room.atWord (fun i => by
    have := hd.fit i; unfold frameEnd at this; omega))
  have hz := hk.add hl (h.room.atWord (fun i => by
    have := hd.fit i; unfold frameEnd at this; dsimp; omega))
  have hw := hr.patch (he.pull (e.hold hm)) hk hz (fun i => by dsimp; omega) hu t
  apply (ha.thenDo hw).congr
  intro i k _
  change put (put (spill (e.m i) _ _) _ _) _ _ k = _
  rw [hprev i]
  exact congrFun (frame_update (hj i) (u i) (d i)) k

end RangeMode.AG
