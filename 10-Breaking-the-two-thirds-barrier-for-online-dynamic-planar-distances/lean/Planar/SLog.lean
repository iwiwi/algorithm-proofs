module
public import Planar.STabulate

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
universe u v
variable {I : Type u} {J : Type v} {G : Ctx I} {H : Ctx J} {p : J → I} {x y z : I → Nat}
  {a b c : I → Int} {t : I → Cell} {d : I → Bool}

theorem Word.pull (h : G.Word a) (q : Access G H p) : H.Word (fun j => a (p j)) :=
  Small.pull (x:=fun i => bits (a i)) h q
theorem Num.pull (h : G.Num a) (q : Access G H p) : H.Num (fun j => a (p j)) :=
  ⟨h.1.pull q,h.2.pull q⟩
theorem Num.ext (h : G.Num a) (w : I → Cell) : (G.extend w).Num a :=
  ⟨h.1.ext w,h.2⟩
theorem Num.same (h : G.Num a) (e : ∀ i, a i = b i) : G.Num b := (funext e) ▸ h
theorem Idx.same (h : G.Idx x) (e : ∀ i, x i = y i) : G.Idx y := (funext e) ▸ h
theorem Num.le (h : G.Num a) (k : G.Num b) : G.Test (fun i => decide (a i ≤ b i)) :=
  (k.lt h).neg.same (by intro i; apply Bool.eq_iff_iff.mpr; simp)
theorem Idx.min (h : G.Idx x) (k : G.Idx y) : G.Idx (fun i => min (x i) (y i)) :=
  cast ((h.int.min k.int).same (by intro i; omega))
theorem Idx.max (h : G.Idx x) (k : G.Idx y) : G.Idx (fun i => max (x i) (y i)) :=
  cast ((h.int.max k.int).same (by intro i; omega))

theorem Idx.pow (h : G.Idx x) (k : Nat) : G.Idx (fun i => x i ^ k) := by
  induction k with
  | zero => exact (Idx.const _ 1).same (by simp)
  | succ k ih => exact (ih.mul h).same (fun _ => (Nat.pow_succ ..).symm)

theorem Count.log (q : G.Count x) : G.Small (fun i => (x i).log2) :=
  Small.le q (by intro i;simp only [bits,Int.natAbs_natCast];omega)

theorem Count.max (h : G.Count x) (k : G.Count y) : G.Count (fun i => max (x i) (y i)) :=
  (h.add k).mono (by intro i;omega)

theorem Count.choose (d : I → Bool) (h : G.Count x) (k : G.Count y) :
    G.Count (fun i => if d i then x i else y i) :=
  (h.add k).mono (by intro i;split <;> omega)

theorem Test.asFast (p : G.Test d) : G.Fast (fun i => bit (d i)) := p

namespace BitLoop
variable (G x)
abbrev Slot (x : I → Nat) := Place (fun i => x i+1)
def ctx (G : Ctx I) (x : I → Nat) := atPlace G (fun i => x i+1)
def more (v : Slot x) := decide (2 ≤ v.j)
abbrev Live (x : I → Nat) := {v : Slot x // more x v = true}
def next (r : Live x) : Slot x :=
  ⟨r.val.i,r.val.j/2,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) r.val.below⟩

variable {G x}

theorem step (r : Live x) :
    r.val.j.log2 = (next x r).j.log2 + 1 := by
  have h : 2 ≤ r.val.j := of_decide_eq_true r.property
  rw [Nat.log2_def,ite_eq_left h];rfl

theorem run (h : G.Count x) : (ctx G x).Fast (fun v => nat v.j.log2) := by
  let H := ctx G x
  have idx : H.Idx Place.j := atPlace_idx (h.add (Count.const _ _))
  have check : H.Test (more x) := (Idx.const H 2).le idx
  refine Paid.quick (unrollFast check (next x) ?_ ?_ ?_ (fun _ => rfl) ?_) idx.2.log
  · let K := H.on (fun i => more x i = true)
    exact K.here.left.pair
      (((idx.use (Subtype.val : Live x → Slot x))).div (Idx.const _ 2)).1
  · apply Fast.same (Idx.const _ 0).1
    intro i
    have a := i.property
    simp [more] at a
    rw [Nat.log2_def,ite_eq_right (by omega)]
  · let K := (H.on (fun i => more x i = true)).extend (fun j => nat (next x j).j.log2)
    have y : K.Idx (fun r => (next x r).j.log2) :=
      ⟨K.here.right,(idx.2.log.count.use (next x))⟩
    exact y.increment.1.same (by intro j; rw [step j])
  · intro j; exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (step j).symm

end BitLoop

theorem Idx.log2 (p : G.Idx x) : G.Idx (fun i => (x i).log2) := by
  let f : I → BitLoop.Slot x := fun i => ⟨i,x i,Nat.lt_succ_self _⟩
  have q : Access (BitLoop.ctx G x) G f := ⟨fun _ => rfl,p.1.add⟩
  exact ⟨(BitLoop.run p.2).pull q,p.2.log.count⟩

end Planar.SCPU.Ctx
