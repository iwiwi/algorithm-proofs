module

public import RangeMode.AgCache

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I : Type} {e : Env I} {l d a n : I → Nat} {v : I → Tape}

/-- Forward memmove with overlap: all source words not yet copied are
intact, including when the two ranges coincide. -/
theorem Region.slide (p : Region e l d n) (ha : Know (e.showing l) a)
    (hd : ∀ i, d i≤a i) (hf : ∀ i, a i+n i≤e.seen i)
    (hv : ∀ i j, j<n i → e.m i (a i+j)=v i j) :
    Act e (fill e d n v) n := by
  let b := fun i j => paint (e.m i) (d i) j (v i)
  have hb : Act e (fill e d n v) (fun i => n i+Probe.total (n i) (fun _ => 0)) := by
    apply Act.times (v:=b) (τ:=fun _ _ => 0) p.room (p.length.pull p.fixed)
    · intro i; simp only [b,paint_zero]; exact EqTo.refl _ _
    let g := e.stage n b
    have hh := e.stage_refines n b p.visible p.room.mem (fun i _ _ => paint_prefix (p.before i))
    have hj := Know.counter e n b
    have he := p.room.stage n b
    have hl (q : Iter n) : d q.i+q.j<g.seen q :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.lt _) (p.fit q.i)
    have hr (q : Iter n) : a q.i+q.j<g.seen q :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left q.lt _) (hf q.i)
    have hx := (p.base.pull hh).add hj (he.atWord hl)
    have hy := (ha.pull hh).add hj (he.atWord hr)
    have hz : Know g (fun q => v q.i q.j) := by
      apply (he.load hy hr).congr
      intro q
      change paint (e.m q.i) (d q.i) q.j (v q.i) (a q.i+q.j)=_
      rw [paint,ite_eq_right (by have := hd q.i; omega),hv _ _ q.lt]
    apply (Act.write he hx hz (fun q => Nat.le_trans (p.low q.i) (Nat.le_add_right ..)) hl).congr
    intro q
    exact fun j _ => congrFun (paint_succ (e.m q.i) (v q.i) (d q.i) q.j) j
  exact hb.mono (by simp [Probe.total_const])

open Thin

def carried (r : Tape) (h d n m : Nat) (v w : Mem) :=
  outcome (outcome r h d n v) (d+2*n) (d+2*n+1) m w

theorem carried_copy (r : Tape) (h d n m : Nat) (v w : Mem) (j : Nat) (hj : j<2*m) :
    carried r h d n m v w (d+2*n+1+j)=coded w j := by
  rw [carried,outcome,put,ite_eq_right (by omega),paint_take hj]

theorem carried_head (r : Tape) (h d n m : Nat) (v w : Mem) :
    carried r h d n m v w (d+2*n)=m := by simp [carried,outcome,put]

theorem carried_prefix (r : Tape) {l h d : Nat} (hl : l≤h) (hd : h<d)
    (n m : Nat) (v w : Mem) : EqTo l (carried r h d n m v w) r := by
  intro j hj
  simp only [carried,outcome,put,paint]
  repeat' first | split | rfl | omega

theorem carried_finish (r : Tape) {h d : Nat} (_hd : h<d) (n m : Nat) (v w : Mem)
    (hz : ∀ j<2*n+1+2*m, r (d+j)=0) :
    put (paint (paint (carried r h d n m v w) d (2*m) (coded w))
      (d+2*m) (2*n+1) (fun _ => 0)) h m = outcome r h d m w := by
  funext j
  by_cases he : j=h
  · simp [put,outcome,he]
  by_cases ha : d+2*m≤j ∧ j<d+2*m+(2*n+1)
  · rw [put,ite_eq_right he,paint,ite_eq_left ha,outcome,put,ite_eq_right he,paint,ite_eq_right (by omega)]
    rw [←Nat.add_sub_cancel' (by omega : d≤j)]
    exact (hz _ (by omega)).symm
  rw [put,ite_eq_right he,paint,ite_eq_right ha,outcome,put,ite_eq_right he]
  simp only [carried,outcome,put,paint]
  split
  · rfl
  repeat' first | split | rfl | omega

end RangeMode.AG
