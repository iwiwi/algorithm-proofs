module

public import RangeMode.AgScreenPane

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Sweep Ladder Probe

def screenScratch (a : Band.Params) := 8*a.Z

theorem context_fit (a : Band.Params) : a.screen.contexts≤a.N := by
  rw [a.contexts]
  apply Nat.le_trans _ a.QN
  rw [←a.GQ,a.M_eq]
  exact Nat.mul_le_mul_left _ (a.power (by decide))

theorem response_time (a : Band.Params) :
    a.screen.cache 0*steps (a.screen.shape 0).a (a.Z^3)≤surveyWork a := by
  have ht : (a.screen.shape 0).a≤a.Z^1 := by
    rw [Nat.pow_one]; exact Nat.le_trans a.wt a.tiny
  exact Nat.le_trans (Nat.mul_le_mul (screen_cache_length a) (step_by a ht (Nat.le_refl _)))
    (survey_near a (by decide : 5≤960))

theorem finalTable_time (a : Band.Params) :
    (a.screen.shape 1).cells*a.Z^3≤surveyWork a := by
  have hx := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) a.screen_size
  change a.screen.directory+(a.screen.parts+(a.screen.shape 1).cells)≤a.W at hx
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : (a.screen.shape 1).cells≤a.W))
    (survey_near a (by decide))

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {t s : I → Nat} {w : I → Tape} {v : I → Nat → Mem}

theorem Survey.rows (p : Survey e a A) (side : Bool) (s : I → Nat) :
    Writes e (fun i => (a i).screen.cache 0)
      (fun i => (a i).screen.rows ((a i).common.P (A i)) 0 side)
      (fun i => surveyWork (a i)) s := by
  apply Writes.mono _ (fun i => response_time (a i))
  unfold Screen.cache Screen.rows
  have hn := p.contexts.know (p.nat (fun _ => context_fit _))
  apply Prints.grid (t:=fun i => steps ((a i).screen.shape 0).a ((a i).Z^3)) hn
    (fun i => Nat.mul_pos (Nat.mul_pos (by decide) (a i).bp) ((a i).screen.shape 0).sp)
    (fun i => steps_pos ((a i).screen.shape 0).ha _)
  intro J g f q hf hq hi
  have pp : Survey g (fun i => a (f i)) (fun i => A (f i)) := p.pull hf
  apply pp.screenTransformer.answers (t:=fun i => (a (f i)).Z^3)
    _ pp.paneSpan (fun _ => Nat.le_refl _) pp.replyWidth (pp.screenN (Know.zero _)).1
  exact ⟨fun hu hk _ => Survey.pane (pp.pull hu) side (hq.pull hu) (fun _ => hi _) hk⟩

theorem Survey.block (p : Survey e a A) :
    Writes e (fun i => (a i).screen.space 0)
      (fun i => (a i).screen.block ((a i).common.P (A i)) 0)
      (fun i => surveyWork (a i)) (fun i => screenScratch (a i)) := by
  have ht := p.screenTransformer.table
  apply (Writes.mono ht (u:=fun i => surveyWork (a i)) _).join
  · exact (p.rows false _).join (p.rows true _)
  intro i
  have hs := Screen.transition (s:=(a i).screen) (i:=0) (Nat.zero_lt_succ _)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hs
    ((a i).constant (by decide : 23≤1024)))) (survey_near (a i) (by decide : 5≤960))

theorem Writes.assembleOne (he : Room e) (hp : Writes e (fun i => w i 0) (fun i => v i 0) t s) :
    Writes e (fun i => storage 1 (w i)) (fun i => Ladder.assemble 1 (w i) (v i)) t s := by
  have hh : Pieces e (fun _ => 1) w v (fun i _ => t i) s := by
    intro J g f j hf _ hi
    rw [show j=(fun _ => 0) by funext i; have : j i<1 := hi i; omega]
    exact hp.pull hf
  apply (hh.assemble he.one).atTime 2
  intro i; simp only [total,Nat.zero_add]; omega

theorem Survey.screen (p : Survey e a A) :
    Writes e (fun i => (a i).screen.words)
      (fun i => (a i).screen.write ((a i).common.P (A i)))
      (fun i => surveyWork (a i)) (fun i => screenScratch (a i)) := by
  apply (p.listings _).join
  have hc := p.codec p.room.one (fun _ => Nat.le_refl _)
  exact (Writes.assembleOne (w:=fun i => (a i).screen.space)
    (v:=fun i => (a i).screen.block ((a i).common.P (A i))) p.room p.block).join
    (Writes.mono (hc.table _) (fun i => finalTable_time _))

end RangeMode.AG
