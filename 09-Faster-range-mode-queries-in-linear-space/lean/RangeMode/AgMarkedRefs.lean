module

public import RangeMode.AgNiceGraph

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
open Sweep (Pool)

def greedyTape (p : Pool) (j : Nat) : Mem := fun i => (p.ref j i : Int)
def greedyTick (p : Pool) (n : Nat) := steps p.G (steps p.G n)
def greedyWork (p : Pool) := (p.P+1)*greedyTick p (p.P+1)

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Pool}
  {j x y n : I → Nat}

theorem Marked.free (h : Marked e a p j) (hn : Know e n)
    (r : Access e n (fun i => (p i).ref (j i)) (fun _ => 0))
    (hx : Know e x) (hi : ∀ i, x i<(p i).G) :
    Test e (fun i => (onGraph (p i) (j i)).free (n i) (x i) 0) n := by
  let z i v := (onGraph (p i) (j i)).free v (x i) 0
  apply (sweep (a:=fun i v => bit (z i v)) (t:=fun _ => 0) h.room hn h.room.one _).mono
    (fun _ => Nat.le_of_eq (Nat.mul_one _))
  intro J g f k hf hk hl hu
  have hb := (h.pull hf).edge (hx.pull hf) (fun _ => hi _) (r.get hf hk hl)
    (fun _ => Pool.ref_lt ..)
  exact Flag.and (b:=fun i => z (f i) (k i)) hu (hb.neg (h.room.pull hf))

theorem Marked.hit (h : Marked e a p j) (hn : Know e n)
    (r : Access e n (fun i => (p i).ref (j i)) (fun _ => 0))
    (hy : Know e y) (hi : ∀ i, y i<(p i).G) :
    Eval e (fun i => (onGraph (p i) (j i)).hits ((onGraph (p i) (j i)).free (n i)) (y i))
      (fun i => steps (p i).G (n i)) := by
  let z i := onGraph (p i) (j i)
  have hu : Access e (fun i => (p i).G) (fun i x => bit ((z i).free (n i) x 0 &&
      (z i).edge x (y i) 0)) n := by
    constructor
    intro J g f k hf hk hl
    have ha := h.pull hf
    exact (ha.free (hn.pull hf) (r.pull hf) hk hl).and
      ((ha.edge hk hl (hy.pull hf) (fun _ => hi _)).atTime _)
  apply Eval.congr (hu.sum h.room h.columns
    (h.nat (fun i => Nat.le_trans (weight_length _ _) (by rw [h.widthG]; exact GN _))))
  intro i
  change _=total (p i).G (fun x => total 1 (fun k =>
    bit ((z i).free (n i) x k && (z i).edge x (y i) k)))
  simp only [total,Nat.zero_add]

theorem Marked.pick (h : Marked e a p j) (hn : Know e n)
    (r : Access e n (fun i => (p i).ref (j i)) (fun _ => 0)) :
    Eval e (fun i => (p i).ref (j i) (n i)) (fun i => greedyTick (p i) (n i)) := by
  have hu : Access e (fun i => (p i).G)
      (fun i => (onGraph (p i) (j i)).hits ((onGraph (p i) (j i)).free (n i)))
      (fun i => steps (p i).G (n i)) :=
    ⟨fun hf hx hi => (h.pull hf).hit (hn.pull hf) (r.pull hf) hx hi⟩
  exact hu.argmax h.room h.columns (fun i => (p i).gp)

theorem Marked.greedy (h : Marked e a p j) :
    Writes e (fun i => (p i).P+1) (fun i => greedyTape (p i) (j i))
      (fun i => greedyWork (p i)) (fun i => 2*((p i).P+1)+1) := by
  apply Writes.history (v:=fun i => (p i).ref (j i))
    (t:=fun i => greedyTick (p i) ((p i).P+1)) h.lastSlot
    (fun i => Nat.le_trans (time_le_steps (p i).gp _) (time_le_steps (p i).gp _))
  intro J g f k hf hk hi hc
  exact ((h.pull hf).pick hk hc).mono (fun i => steps_le (Nat.le_refl _)
    (steps_le (Nat.le_refl _) (Nat.le_of_lt (hi i))))

end RangeMode.AG
