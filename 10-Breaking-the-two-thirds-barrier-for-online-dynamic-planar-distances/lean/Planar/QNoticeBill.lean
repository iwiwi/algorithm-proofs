module
public import Planar.QNotify

@[expose] public section

namespace Planar.QFast.Book
open Planar.QMinimum Planar.QMinimum.Tree Planar.Credit Planar.QCircuit

variable {V : Type} (b : Book V) (x : Hub) {H a : Nat}

def initCost :=
  b.volume + total (fun i => (b.get i).startCost) (List.range b.count) +
    seedCost (b.price b.emptyHub) 1 (b.existsAt b.emptyHub) (b.count.log2+1) 0 b.count

def eventCost (k : Key) (a : Nat) :=
  let y := b.putState x k a
  2 + (b.get k.1).putCost (x.state k.1) k.2 a +
    total (weight (b.price y) 1)
      (merges (b.price y) 1 k.1 (b.existsAt y k.1) (b.count.log2+1) 0 b.count x.root)

def batchCost (a : Nat) : List Key → Hub → Nat
  | [],_ => 0
  | k::ks,x => b.eventCost x k a + batchCost a ks (b.step x k a)

def rate (H : Nat) := Heap.rate H + 2 + H*(joinRate 1 H+1)

def queryCost (x : Hub) := (x.root.route 0).length+2

variable {b x} {k : Key} {ks : List Key}

theorem Ok.look (p : b.Ok x) (w : b.count.log2+1 ≤ H) : queryCost x ≤ H+2 :=
  Nat.add_le_add_right (Nat.le_trans (x.root.route_len _)
    (Nat.le_trans (p.main.tall (Heap.deep _)) w)) _

theorem monotone {h : Nat} (g : h ≤ H) : joinRate 1 h ≤ joinRate 1 H :=
  Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega : h+h+3 ≤ H+H+3))

theorem Ok.event (p : b.Ok x) (q : b.valid H) (w : b.count.log2+1 ≤ H)
    (h : b.has k) (f : seen x k = none) (a : Nat) : b.eventCost x k a ≤ rate H := by
  have e := p.main.trace (single (b.price (b.putState x k a)) b.count) (identical b x k a)
    (Nat.zero_le _) h.1 (Nat.le_refl _) (Heap.deep _) (b.existsAt (b.putState x k a) k.1)
  have c := Nat.le_trans e (Nat.mul_le_mul w (Nat.succ_le_succ (monotone w)))
  obtain ⟨o,r⟩ := q _ h.1
  have g := Page.put_bound o (p.slot _ h.1) r h.2 f a
  unfold rate eventCost
  dsimp only
  exact Nat.add_le_add (by omega) c

theorem Ok.charged (p : b.Ok x) (q : b.valid H) (w : b.count.log2+1 ≤ H) (a : Nat)
    (f : ∀ k ∈ ks, b.has k ∧ seen x k = none) (u : ks.Nodup) :
    b.batchCost a ks x ≤ rate H * ks.length := by
  induction ks generalizing x with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    obtain ⟨ne,v⟩ := List.nodup_cons.mp u
    obtain ⟨h,t⟩ := f k List.mem_cons_self
    rw [batchCost,List.length_cons,Nat.mul_succ,Nat.add_comm _ (rate H)]
    refine Nat.add_le_add (p.event q w h t a) (ih (p.next q h t a) ?_ v)
    intro z m
    rw [step_seen,ite_eq_right (show z ≠ k by intro e;subst z;contradiction)]
    exact f z (List.mem_cons_of_mem _ m)

def budget (b : Book V) (H : Nat) :=
  b.volume + Heap.rate H*(b.volume+b.count) + (b.count+1)*(joinRate 1 H +2)

theorem prepare (q : b.valid H) (w : b.count.log2+1 ≤ H) : b.initCost ≤ b.budget H := by
  have a := total_le (List.range b.count) (fun i => (b.get i).startCost)
    (fun i => Heap.rate H*((b.get i).size+1)) (by
      intro i m
      obtain ⟨h,r⟩ := q _ (List.mem_range.mp m)
      rw [Nat.mul_comm];exact Page.payment h r)
  rw [total_scale,total_add,total_const,List.length_range,Nat.one_mul] at a
  have t := grow (single (b.price b.emptyHub) b.count) (Nat.le_refl _)
    (Heap.deep _) (b.existsAt b.emptyHub)
  have u := Nat.le_trans t (Nat.mul_le_mul (show max (b.count-0) 1 ≤ b.count+1 by omega)
    (Nat.add_le_add_right (monotone w) 2))
  exact Nat.add_le_add (Nat.add_le_add_left a _) (Nat.le_trans (Nat.le_add_right ..) u)

end Planar.QFast.Book
