module

public import RangeMode.AgGated

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Digits

def winnerAt (a : Band.Params) (A : List Nat) (x y i j : Nat) :=
  Directory.champion (score (a.common.P A) (pair a.M x i) (pair a.M y j)) a.core.b.p.D

def winners (a : Band.Params) (A : List Nat) (x y i : Nat) : Mem :=
  fun j => (winnerAt a A x y i j : Int)

def blockCost {a : Band.Params} (z : Geometry a) (A : List Nat) (x y : Nat) :=
  edgeWork a 2 + a.d*z.grid.backupWidth (a.common.P A) x y

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y i j s : I → Nat}

theorem Scalars.coordinate (h : Scalars e a) (hx : Know e x) (hi : ∀ k, x k<(a k).G)
    (hj : Know e j) (hu : ∀ k, j k<(a k).M) :
    Know e (fun k => pair (a k).M (x k) (j k)) := by
  apply (hx.addr.pair hj.addr h.M.addr h.room).know
  apply h.nat
  intro k
  exact Nat.le_trans (Nat.le_of_lt (pair_lt (hi k) (hu k)))
    (Nat.le_trans (Nat.le_of_eq (a k).GQ) (a k).QN)

theorem Scoring.winnerAt (h : Scoring e a A)
    (hx : Know e x) (hi : ∀ k, x k<(a k).G) (hy : Know e y) (hl : ∀ k, y k<(a k).G)
    (hi' : Know e i) (hi'' : ∀ k, i k<(a k).M) (hj : Know e j) (hj' : ∀ k, j k<(a k).M) :
    Eval e (fun k => AG.winnerAt (a k) (A k) (x k) (y k) (i k) (j k)) (fun k => (a k).d) := by
  have hu := h.score (h.coordinate hx hi hi' hi'') (h.coordinate hy hl hj hj')
  have hs : Access e (fun k => (a k).core.b.p.D)
      (fun k => RangeMode.score ((a k).common.P (A k)) (pair (a k).M (x k) (i k))
        (pair (a k).M (y k) (j k))) (fun _ => 0) :=
    ⟨fun hf hk _ => hu.get hf hk⟩
  apply (hs.argmax h.room h.keyCount (fun k => by rw [frameD]; exact (a k).dp)).mono
  intro k; simp [steps,frameD]

theorem Scoring.winnerRow (h : Scoring e a A)
    (hx : Know e x) (hi : ∀ k, x k<(a k).G) (hy : Know e y) (hl : ∀ k, y k<(a k).G)
    (hi' : Know e i) (hi'' : ∀ k, i k<(a k).M) :
    Writes e (fun k => (a k).M) (fun k => winners (a k) (A k) (x k) (y k) (i k))
      (fun k => (a k).M*(a k).d) s := by
  refine (Writes.nat (r:=fun k => AG.winnerAt (a k) (A k) (x k) (y k) (i k))
    (t:=fun k => (a k).d) h.M ?_).atTime 2 ?_
  · constructor
    intro J g f j hf hj hj'
    exact (h.pull hf).winnerAt (hx.pull hf) (fun _ => hi _) (hy.pull hf) (fun _ => hl _)
      (hi'.pull hf) (fun _ => hi'' _) hj hj'
  intro k; rw [steps,Nat.mul_add,Nat.mul_one]
  have := Nat.le_mul_of_pos_right (a k).M (a k).dp; omega

theorem Scoring.winnerGrid (h : Scoring e a A)
    (hx : Know e x) (hi : ∀ k, x k<(a k).G) (hy : Know e y) (hl : ∀ k, y k<(a k).G) :
    Writes e (fun k => (a k).M*(a k).M)
      (fun k => pack (a k).M (winners (a k) (A k) (x k) (y k)))
      (fun k => (a k).M*((a k).M*(a k).d)) s := by
  refine Writes.times h.M (fun k => Nat.mul_pos (Nat.pow_pos (by decide)) (a k).dp) ?_
  intro J g f j hf hj hj'
  exact (h.pull hf).winnerRow (hx.pull hf) (fun _ => hi _) (hy.pull hf) (fun _ => hl _) hj hj'

end RangeMode.AG
