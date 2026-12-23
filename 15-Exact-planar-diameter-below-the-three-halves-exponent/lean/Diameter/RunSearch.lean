module

public import Diameter.Notify
public import Diameter.Rotation.QMass

@[expose] public section

/-!
# Total search time

The search receives an incidence array, a kernel and the cache from
the previous search. Bank charges telescope across visits and across
searches. The number of updates is exactly the incidence count.
-/

namespace Diameter.Search.Law

open Engine Bid Planar.Credit Planar.QCircuit

variable {C T : Type} [Inhabited C] [Inhabited T]
  {g : Network} {n h : Nat} {d : Nat → Int} {f : Signal C T}
  {beg : Nat → C → Prop} {bank : Nat → C → Nat} {fee : Nat} {a : Jobs}
  {x : Bid} {xs : List Bid} {s : Engine C T} {k : Nat}
  (L : Law g n h d f beg bank fee)

def cost (a : Jobs) (h fee v : Nat) := 5 + notifyFee h fee*(jobs a v).length

structure Finished (L : Law g n h d f beg bank fee) (o : Output C) (xs : List Bid) : Prop where
  hist : History d n (o.labels.reverse++xs)
  full : (o.labels.reverse++xs).length = n+1
  last : ∀ j, j < 2^h → ∃ t, L.current j (o.labels.reverse++xs) (o.cache.key j).out t

theorem loop_spec (index : Indexed g a h n) (lab : Labels g n d)
    (state : L.At s (fun _ => xs)) (hist : History d n (x::xs))
    (len : k+xs.length = n) :
    let z := loop f h a k x s
    L.Finished z.out xs ∧ z.work+wealth bank s.cache (2^h) ≤
      total (cost a h fee) (z.out.labels.map Bid.dst) + wealth bank z.out.cache (2^h) := by
  induction k generalizing s x xs with
  | zero =>
    obtain ⟨v,w⟩ := L.notify index state hist
    simp only [loop,List.map_cons,List.map_nil,total,cost]
    refine ⟨⟨hist,by simp; omega,fun j hj => ⟨_,v.localOK j hj⟩⟩,by omega⟩
  | succ k ih =>
    let t := distribute f h a x s
    obtain ⟨v,w⟩ := L.notify index state hist
    obtain ⟨i,least⟩ := lab.least hist.1 (by simp; omega)
    have b : t.out.queue.first = some (priority d i) := lab.chosen hist.1 least v.serves.best
    have z : t.out.queue.first.getD default = priority d i := by rw [b]; rfl
    have new : History d n (t.out.queue.first.getD default :: x::xs) := by
      rw [z]
      exact hist.extend least
    obtain ⟨r,c⟩ := ih v new (by simp; omega)
    let result := (loop f h a k (t.out.queue.first.getD default) t.out).out
    have e : (x::result.labels).reverse++xs = result.labels.reverse++(x::xs) := by simp
    rw [loop]
    refine ⟨?_,?_⟩
    · change L.Finished ⟨result.cache,x::result.labels⟩ xs
      constructor
      · dsimp only; rw [e]; exact r.hist
      · dsimp only; rw [e]; exact r.full
      · dsimp only; rw [e]; exact r.last
    · simp only [List.map_cons,total,cost,t] at c ⊢
      omega

def count (a : Jobs) (n : Nat) := total (fun v => (jobs a v).length) (List.range (n+1))

theorem total_cost (a : Jobs) (h fee : Nat) (vs : List Nat) :
    total (cost a h fee) vs =
      5*vs.length + notifyFee h fee * total (fun v => (jobs a v).length) vs := by
  induction vs with
  | nil => simp [total]
  | cons u vs ih =>
    rw [total,total,ih,List.length_cons,Nat.mul_succ,Nat.mul_add,cost]
    omega

def charge (a : Jobs) (n h fee : Nat) := 1+5*(n+1)+notifyFee h fee*count a n

theorem run_spec {c : Trie C} (index : Indexed g a h n) (lab : Labels g n d)
    (ready : Ready c h beg) :
    let z := run f h a n c
    L.Finished z.out [] ∧ (z.out.labels.map Bid.dst).Perm (List.range (n+1)) ∧
      (∀ x ∈ z.out.labels, x.cost = d x.dst) ∧
      z.work+wealth bank c (2^h) ≤ charge a n h fee + wealth bank z.out.cache (2^h) := by
  obtain ⟨done,w⟩ := L.loop_spec (k:=n) index lab (L.initial ready) lab.initial (by simp)
  have p := done.hist.1.full done.full
  rw [List.append_nil,List.map_reverse] at p
  have perm := (List.reverse_perm _).symm.trans p
  have eq := total_perm perm (cost a h fee)
  rw [eq,total_cost,List.length_range] at w
  simp only [run,Meter.add_out,Meter.add_work,charge,count]
  refine ⟨done,perm,?_,?_⟩
  · intro x m
    exact (done.hist.1.2.2.1 x (by simp [m])).2
  · dsimp only [beginWith] at w ⊢
    omega

end Diameter.Search.Law
