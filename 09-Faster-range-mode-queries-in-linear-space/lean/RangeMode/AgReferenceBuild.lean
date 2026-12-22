module

public import RangeMode.AgRefs

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def refWork (a : Band.Params) (n : Nat) := steps a.G (steps a.G (steps a.d n))
def refsTime (a : Band.Params) := a.Z*refWork a a.Z

theorem hit_limit (p : Ref.Graph) (v : Ref.Graph.State) (h : Nat) :
    p.hits v h≤p.G*p.d :=
  total_bound (fun _ _ => weight_length _ _)

theorem ref_lower (a : Band.Params) : a.Z≤refWork a a.Z :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_mul_of_pos_left _ a.dp)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_mul_of_pos_left _ a.gp)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ a.gp)))))

variable {I : Type} {e : Env I} {n x y k : I → Nat}
  {a : I → Band.Params} {A : I → List Nat}

theorem Refs.load (p : Refs e a A n) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => (net (a i) (A i)).load (n i) (x i) (y i))
      (fun i => steps (a i).d (n i)) := by
  have hu : Access e (fun i => (net (a i) (A i)).d)
      (fun i j => bit ((net (a i) (A i)).free (n i) (x i) j &&
        (net (a i) (A i)).edge (x i) (y i) j)) n :=
    ⟨fun hf hk _ => (p.pull hf).pairHit (hx.pull hf) (fun _ => hi _)
      (hy.pull hf) (fun _ => hj _) hk⟩
  apply (hu.sum p.room p.keyCount _).mono
  · exact fun i => steps_le (Nat.le_of_eq (frameD _)) (Nat.le_refl _)
  exact p.nat (fun i => Nat.le_trans (weight_length _ _)
    (Nat.le_trans (Nat.le_of_eq (frameD _)) (Nat.le_trans (a i).dq (a i).QN)))

theorem Refs.hits (p : Refs e a A n) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Eval e (fun i => (net (a i) (A i)).hits ((net (a i) (A i)).free (n i)) (y i))
      (fun i => steps (a i).G (steps (a i).d (n i))) := by
  have hu : Access e (fun i => (a i).G)
      (fun i j => (net (a i) (A i)).load (n i) j (y i))
      (fun i => steps (a i).d (n i)) :=
    ⟨fun hf hx hi => (p.pull hf).load hx hi (hy.pull hf) (fun _ => hj _)⟩
  apply hu.sum p.room p.G
  apply p.square
  intro i
  exact Nat.le_trans (hit_limit (net (a i) (A i)) ((net (a i) (A i)).free (n i)) (y i))
    (by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.le_trans (a i).g_le (a i).QN)
        (Nat.le_trans (Nat.le_of_eq (frameD (a i))) (Nat.le_trans (a i).dq (a i).QN)))

theorem Refs.pick (p : Refs e a A n) :
    Eval e (fun i => (net (a i) (A i)).ref (n i)) (fun i => refWork (a i) (n i)) := by
  have hu : Access e (fun i => (a i).G)
      (fun i => (net (a i) (A i)).hits ((net (a i) (A i)).free (n i)))
      (fun i => steps (a i).G (steps (a i).d (n i))) :=
    ⟨fun hf hy hj => (p.pull hf).hits hy hj⟩
  exact hu.argmax p.room p.G (fun _ => Band.Params.gp _)

theorem Centered.buildRefs (p : Centered e a A) :
    Writes e (fun i => (a i).Z) (fun i j => ((net (a i) (A i)).ref j : Int))
      (fun i => refsTime (a i)) (fun i => 2*(a i).Z+1) := by
  apply Writes.history (v:=fun i => (net (a i) (A i)).ref)
    (t:=fun i => refWork (a i) (a i).Z) p.Z (fun _ => ref_lower _)
  intro J g f j hf hj hi hc
  exact (Refs.mk (p.pull hf) hj hc).pick.mono (fun i => steps_le (Nat.le_refl _)
    (steps_le (Nat.le_refl _) (steps_le (Nat.le_refl _) (Nat.le_of_lt (hi i)))))

end RangeMode.AG
