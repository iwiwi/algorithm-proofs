module

public import RangeMode.AgAtlasWrite
public import RangeMode.AgDeskBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

theorem entry_len (a : Band.Params) : patternCount a*a.screen.contexts≤a.G*a.Q := by
  rw [a.contexts,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans
    (Zpower_le a (pattern_count _) (Nat.le_refl _))
    (Nat.le_trans (a.power (by decide)) (Nat.le_trans a.strong a.BQ)))

theorem bank_time (a : Band.Params) :
    patternCount a*a.screen.contexts*(a.B*a.Z^35)≤surveyWork a := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (entry_len _))
  rw [←Nat.mul_assoc]
  exact stage_mono _ (by decide)

theorem entry_split {a : Band.Params} {u : Nat}
    (hi : u<patternCount a*a.screen.contexts) :
    u/a.screen.contexts/a.zone.types<a.screen.delay ∧ u%a.screen.contexts<a.screen.contexts := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hq := Nat.pos_of_mul_pos_left hp
  have ht := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hp)
  exact ⟨(Nat.div_lt_iff_lt_mul ht).mpr ((Nat.div_lt_iff_lt_mul hq).mpr hi),Nat.mod_lt _ hq⟩

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {u : I → Nat}

theorem IndexedGrid.contextCount (h : IndexedGrid e a A z) :
    Know e (fun i => (a i).screen.contexts) :=
  h.contexts.know (h.nat (fun _ => context_fit _))

theorem IndexedGrid.entryCount (h : IndexedGrid e a A z) :
    Know e (fun i => (z i).grid.entries) :=
  ((h.delay.mul h.kinds.addr h.room).mul h.contexts h.room).know
    (h.word (fun _ => pattern_address _))

theorem IndexedGrid.reserve (h : IndexedGrid e a A z) (r : Bool)
    (hu : Know e u) (hi : ∀ i, u i<(z i).grid.entries) :
    Writes e (fun i => (a i).bins.size)
      (fun i =>
        let q := u i%(a i).screen.contexts
        let v := q/(a i).screen.seeds/(a i).screen.rad/(a i).screen.rad
        let l := u i/(a i).screen.contexts/(a i).zone.types
        let c := u i/(a i).screen.contexts%(a i).zone.types
        (a i).bins.store (((z i).grid.z r).lookup ((a i).common.P (A i)) l v c)
          ((a i).screen.pane ((a i).common.P (A i)) 0 (!r) q))
      (fun i => (a i).B*(a i).Z^35) (fun i => (a i).Z^19) := by
  have hq := hu.mod h.contextCount
  have hw := hu.div h.contextCount
  have hd i := entry_split (a:=a i) (hi i)
  have hv := ((hq.div h.seeds).div h.rad).div h.rad
  have hm := (h.side r).scan (hw.div h.kinds) (fun i => (hd i).1)
    hv (fun i => pane_lt (hd i).2) (hw.mod h.kinds)
  refine BinInput.store ⟨h.toScalars,hm,?_⟩
  intro J g f k hf hk _
  exact Survey.pane (h.toRefs.pull hf) (!r) (hq.pull hf) (fun _ => (hd _).2) hk

theorem IndexedGrid.bank (h : IndexedGrid e a A z) (r : Bool) :
    Writes e (fun i => (z i).grid.volume) (fun i => (z i).grid.bank ((a i).common.P (A i)) r)
      (fun i => surveyWork (a i)) (fun i => (a i).Z^19) := by
  unfold Twin.Grid.bank Twin.Grid.volume
  apply Writes.mono _ (fun i => bank_time (a i))
  refine Writes.times (m:=fun i => (a i).bins.size) h.entryCount
    (fun i => Nat.mul_pos (a i).bp (Zpower_pos ..)) ?_
  intro J g f u hf hu hi
  exact (h.pull hf).reserve r hu hi

theorem IndexedGrid.write (h : IndexedGrid e a A z) :
    Writes e (fun i => (z i).grid.words)
      (fun i => (z i).grid.write ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => filterSpace (a i)) := by
  refine h.desk.join (((h.bank true).join (h.bank false)).space ?_)
  exact fun _ => Nat.le_trans (powW _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))

end RangeMode.AG
