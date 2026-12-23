module

public import Diameter.ClippedCycle
public import Diameter.Cofacial

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit Cycles TimeLine

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree}

structure View (V D : Type) where
  height : V → Nat
  chosen : D → Bool

structure Breadth (a : A.Tree) (z : View V D) : Prop where
  shallow : a.Shallow (fun _ => True)
  levels : ∀ x, z.height x = a.depth x
  mask : ∀ d, z.chosen d = true ↔ a.on d

def singleton (A : Layout V D) (face : D → F) (s : D) : A.Listing face 1 :=
  ⟨s,fun _ => s,fun _ _ => rfl,fun _ _ _ _ => by omega⟩

theorem distance (q : V → Int) (u : RootMetric a (fun _ => 1) q)
    (x : V) : q x = (a.depth x : Int) := by
  by_cases e : x = a.root
  · rw [e,u.zero,a.zero,Int.natCast_zero]
  rw [u.step x e,distance q u (a.parent x),a.rise x e,Int.natCast_add,Int.natCast_one]
  rfl
termination_by a.depth x
decreasing_by exact a.less e

def treeBits (J : Index D h) (rev : D → D) (jobs : Trees.Parents V D) :
    Meter (D → Bool) :=
  let ds := now 0 (Trees.exclude rev jobs)
  let t := Masks.mark (code J) ds
  let m := Slots.store J (fun d => t.out.key (code J d))
  ⟨Slots.atKey J m.out,9*jobs.length+4+t.work+m.work⟩

def maskCost (h k b : Nat) := 9*b+4+(1+2*b*(k+2))+(2+(k+1+4)*h)

theorem treeBits_spec (J : Index D h) (cap : h ≤ 2^k)
    {jobs : Trees.Parents V D} {b : Nat}
    (u : Trees.Scheduled a jobs 0) (le : jobs.length ≤ b) :
    let z := treeBits J A.rev jobs
    (∀ d, z.out d = true ↔ a.on d) ∧ z.work ≤ maskCost h k b := by
  let ds := now 0 (Trees.exclude A.rev jobs)
  have key := codes J cap
  have len : ds.length ≤ 2*b := by
    unfold ds now
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [Trees.exclude_length];exact Nat.mul_le_mul_left _ le
  have cost := Masks.mark_fee key ds
  have t := Slots.cost J (g:=fun d => (Masks.mark (code J) ds).out.key (code J d))
    (k:=k+1) (fun d => Trie.key_cost _ (key.size d))
  constructor
  · intro d
    dsimp only [treeBits]
    rw [Slots.load]
    exact (Masks.bit_iff key ds d).trans u.mem
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
    (Nat.le_trans cost (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))) t

variable [DecidableEq D] [Inhabited V] [Inhabited D]

def breadth (g : Data V D F n h f) (s : D) (k : Nat) : Meter (View V D) :=
  let d := Cofacial.build g.A g.vertices g.darts (fun _ => 1) s (fun _ : Fin 1 => s) k
  let b := treeBits g.darts g.A.rev d.out.changes
  let z := Slots.store g.vertices (d.out.query 0)
  ⟨⟨fun x => (Slots.atKey g.vertices z.out x).toNat,b.out⟩,d.work+b.work+z.work+3⟩

def breadthCost (n h k : Nat) :=
  Cofacial.fee n h 1 k+maskCost h k (Cofacial.limit h 1 k)+
    (2+(Cofacial.price k+4)*n)+3

theorem breadth_spec (S : A.Sphere face n h f) (s : D) (cap : n+h+2 < 2^k) :
    let z := breadth (data S) s k
    (∃ a : A.Tree, Breadth a z.out) ∧ z.work ≤ breadthCost n h k := by
  let d := Cofacial.build A S.vertices S.darts (fun _ => 1) s (fun _ : Fin 1 => s) k
  obtain ⟨q,len,time⟩ := Cofacial.build_spec S (singleton A face s) (w:=fun _ => 1)
    (k:=k) (fun _ => by decide) (by decide) (by omega) (by omega)
  obtain ⟨a,_,sch,metric⟩ := q.trees 0 (by decide)
  have b := treeBits_spec S.darts (k:=k) (by omega) sch len
  have t := Slots.cost S.vertices (fun x => q.cost 0 (by decide) x)
  refine ⟨⟨a,?_,?_,b.1⟩,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add time b.2) t) _⟩
  · intro d _
    have e := metric.upper d
    rw [distance _ metric,distance _ metric] at e
    omega
  intro x
  change (Slots.atKey S.vertices (Slots.store S.vertices (d.out.query 0)).out x).toNat = _
  rw [Slots.load]
  exact (congrArg Int.toNat (distance _ metric x)).trans (Int.toNat_natCast _)

end Diameter.Separator
