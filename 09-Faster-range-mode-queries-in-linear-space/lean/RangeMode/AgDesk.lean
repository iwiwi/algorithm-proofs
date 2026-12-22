module

public import RangeMode.AgTwinRead

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

theorem ticket_ok {a : Band.Params} {P : Prefixes} {m : Mem} {u v z : Nat}
    (hm : Agrees a.grid.words m (a.grid.write P))
    (hu : u<a.G) (hv : v<a.G) (he : u≤v) (hl : a.grid.lost P u v=false) (hz : z<4) :
    Agrees a.bins.size (deskLeft a m u v z) (a.grid.lmem P u v z) ∧
    Agrees a.bins.size (deskRight a m u v z) (a.grid.rmem P u v z) ∧
    deskSeed a m u v z<a.bins.seeds := by
  have hx := Twin.Grid.assigned (left_part (right_part hm)) hu hv he hl z
  have hy := Twin.Grid.assigned (right_part (right_part hm)) hu hv he hl z
  have ht : Agrees 3 (ticketAt a m u v z) (a.grid.ticket P u v z) :=
    pack_at (pack_at (pack_at (left_part hm) hu) hv) hz
  rw [deskLeft,deskRight,deskSeed,ht 0 (by decide),ht 1 (by decide),ht 2 (by decide)]
  exact ⟨hx,hy,(Meet.least_spec a.bins.sp _).1⟩

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l u v z : I → Nat} {m : I → Mem} {y : I → Tape}

theorem QueryContext.get (h : QueryContext e a A l)
    (hm : Reader (e.showing l) m) (hy : Instant (e.showing l) y)
    (hu : Know (e.showing l) u) (hv : Know (e.showing l) v) (hz : Know (e.showing l) z)
    (ha : ∀ i, Agrees (a i).grid.words (m i)
      ((a i).grid.write ((a i).common.P (A i))))
    (hi : ∀ i, u i<(a i).G) (hj : ∀ i, v i<(a i).G) (he : ∀ i, u i≤v i)
    (hl : ∀ i, (a i).grid.lost ((a i).common.P (A i)) (u i) (v i)=false) (hk : ∀ i, z i<4) :
    Eval e (fun i => ((a i).grid.get (m i) (y i) (u i) (v i) (z i)).val)
      (fun i => (a i).B) := by
  have hh (i) := ticket_ok (ha i) (hi i) (hj i) (he i) (hl i) (hk i)
  obtain ⟨hx,hw,hs⟩ := h.tickets hm hu hv hz
  have ht (i) := (Twin.Grid.get_ok (p:=(a i).grid) (a i).pace (h.mono i)
    (ha i) (hi i) (hj i) (he i) (hl i) (hk i) (y i)).1
  let f := fun i => (a i).bins.run (deskLeft (a i) (m i) (u i) (v i) (z i))
    (deskRight (a i) (m i) (u i) (v i) (z i))
    (deskSeed (a i) (m i) (u i) (v i) (z i)) (y i)
  have hf (i) : (f i).time ≤ 120000000*(a i).B := by
    have hx' : 128+(f i).time≤128+120000000*(a i).B := ht i
    omega
  have hb := h.scalars.bins.run hx hw hy hs h.spare h.pos
    (fun i => Nat.le_trans (hf i) (Nat.mul_le_mul_right _ (by decide : 120000000≤682000000000)))
    (fun i => (hh i).1) (fun i => (hh i).2.1)
    (fun _ _ _ => bin_small _ _ _ _) (fun _ _ _ => bin_small _ _ _ _) (fun i => (hh i).2.2)
  apply hb.atTime 120000001
  intro i
  change (a i).B+(f i).time+1≤120000001*((a i).B+1)
  have := hf i; omega

theorem QueryContext.fourRace {w : I → Nat → Work Nat}
    (h : QueryContext e a A l) (hy : Instant (e.showing l) y)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know (g.showing (fun i => l (f i))) j → (∀ i, j i<4) →
      Eval g (fun i => (w (f i) (j i)).val) (fun i => (a (f i)).B)) :
    Eval e (fun i => (Meet.race (y i) (w i) 4).val) (fun i => (a i).B) := by
  have hx : Access e (fun _ => 4) (fun i j => (w i j).val) (fun i => (a i).B) := by
    refine ⟨?_⟩
    intro J g f j hf hj hi
    apply (hj.eval _).pin (fun i => l (f i))
    intro k hk hz
    exact step (hf.trans hk) hz hi
  have hh := hx.uniform h.spare.room ((h.scalars.lit 4 (by decide)).pull h.spare.freeze)
    (fun _ => by decide) (hy.pull h.spare.freeze)
  exact hh.atTime 5 (fun _ => by omega)

theorem QueryContext.desk (h : QueryContext e a A l)
    (hm : Reader (e.showing l) m) (hy : Instant (e.showing l) y)
    (hu : Know (e.showing l) u) (hv : Know (e.showing l) v)
    (ha : ∀ i, Agrees (a i).grid.words (m i)
      ((a i).grid.write ((a i).common.P (A i))))
    (hi : ∀ i, u i<(a i).G) (hj : ∀ i, v i<(a i).G) (he : ∀ i, u i≤v i)
    (hl : ∀ i, (a i).grid.lost ((a i).common.P (A i)) (u i) (v i)=false) :
    Eval e (fun i => ((a i).grid.query (m i) (y i) (u i) (v i)).val)
      (fun i => (a i).B) := by
  apply h.fourRace (w:=fun i => (a i).grid.get (m i) (y i) (u i) (v i)) hy
  intro J g f j hf hz hk
  have hh := h.short hf
  exact (h.pull hf).get (hm.pull hh) (hy.pull hh) (hu.pull hh) (hv.pull hh) hz
    (fun _ => ha _) (fun _ => hi _) (fun _ => hj _) (fun _ => he _) (fun _ => hl _) hk

end RangeMode.AG
