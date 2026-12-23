module

public import Convolution.Wide.Bound
public import Convolution.Witness.Convert

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Each packing and unpacking scan is linear in the array length and
linear in the input precision up to a polynomial in n. -/

namespace MSSC.Wide
open Witness

def scanBudget (n b : Nat) := 2^n * (b+1)

theorem scan_size {A I : Type} {l : I → List A} {n b : I → Nat} (hl : ∀ i, (l i).length = 2^n i) :
    Within n (fun i => mass (l i) (fun _ => (b i+1)+1)) (fun i => scanBudget (n i) (b i)) := by
  simp only [mass_const,hl,Nat.mul_add,Nat.mul_one,scanBudget]
  exact (Within.refl _ _).add (loop_linear (fun i => Nat.succ_pos _) (.refl _ _))

abbrev frontBudget (x : Start) := scanBudget x.n x.b
abbrev backBudget (x : Finish) := scanBudget x.n x.b
abbrev zip (x : Start) := (List.range (2^x.n)).zip x.f

def dim : Param Start.n Start.raw Start.n := ⟨(Fast.id _).fst,Poly.base _⟩

def zipped : Work Start.n Start.raw zip frontBudget := by
  have h := Batch.range dim.pow2
  have hv := (Fast.id (n:=Start.n) Start.raw).snd.snd.fst
  have c : Within Start.n (fun x => 2^x.n) frontBudget :=
    loop_linear (fun x => Nat.succ_pos x.b) (.refl _ _)
  exact ((h.code.both (hv.work _)).thenDo
    ((Work.zip _ _).budget (h.count.add ((Poly.const 1).within _)))).budget c

def precision : Work Start.n Start.raw (fun x => x.n+x.b) frontBudget := by
  have h := (Long.short dim.known.cast _).add (takeNat (Fast.id _).snd.fst)
  have s := h.size
  have k : Within Start.n (fun x => (x.b+1)) frontBudget :=
    .by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply ((h.code.thenDo ((Work.toNat _).budget s)).budget k).change
  intro x; change ((x.n:Int) + x.b).toNat = x.n+x.b; rw [← Int.natCast_add,Int.toNat_natCast]

def packF : Work Start.n Start.raw (fun x => left x.n x.f) frontBudget := by
  let k (p : AtList zip) := p.1.b+1
  let n (p : AtList zip) := p.1.n
  have input := Fast.id (n := n) (fun p : AtList zip => (p.1.raw,p.2.val))
  have vi : Small n (fun p => p.2.val.1) :=
    (Small.pow2 (Poly.base n)).le fun p =>
      Nat.le_of_lt (List.mem_range.mp (List.of_mem_zip p.2.property).1)
  have idx := Long.short (input.snd.fst.see vi).cast k
  have val := Long.read input.snd.snd
    (fun p => Nat.le_of_lt (p.1.hf.2 _ (List.of_mem_zip p.2.property).2))
    (show Within n (fun p => p.1.b) k from .by_le fun _ => Nat.le_succ _)
  have r := dim.pow2.cast.member zip
  exact zipped.collect (f := fun x p => radix x.n * p.2 + (p.1 : Int))
    (w := fun x _ => (x.b+1)) (((val.mul r).add idx).code.change fun _ => by rw [Int.mul_comm]; rfl)
    (scan_size (fun x => by simp [zip,x.hf.1]))

def packG : Work Start.n Start.raw (fun x => right x.n x.g) frontBudget := by
  let k (p : AtList Start.g) := p.1.b+1
  let n (p : AtList Start.g) := p.1.n
  have input := Fast.id (n := n) (fun p : AtList Start.g => (p.1.raw,p.2.val))
  have val := Long.read input.snd
    (fun p => Nat.le_of_lt (p.1.hg.2 _ p.2.property))
    (show Within n (fun p => p.1.b) k from .by_le fun _ => Nat.le_succ _)
  have r := dim.pow2.cast.member Start.g
  exact ((Fast.id (n:=Start.n) Start.raw).snd.snd.snd.work frontBudget).collect
    (f := fun (x : Start) v => radix x.n * v) (w := fun (x : Start) _ => (x.b+1))
    ((val.mul r).code.change fun _ => Int.mul_comm ..) (scan_size (fun (x : Start) => x.hg.1))

def prepare : Work Start.n Start.raw Start.packed frontBudget :=
  (dim.fast.work _).both (precision.both (packF.both packG))

def recover : Work Finish.n Finish.raw Finish.results backBudget := by
  let k (p : AtList Finish.z) := p.1.b+1
  let n (p : AtList Finish.z) := p.1.n
  have d : Param Finish.n Finish.raw Finish.n := ⟨(Fast.id _).fst,Poly.base _⟩
  have input := Fast.id (n := n) (fun p : AtList Finish.z => (p.1.raw,p.2.val))
  have bw : Within n (fun p => p.1.n+p.1.b+1) k :=
    (((Poly.base n).within k).add (.by_le fun _ => Nat.le_succ _)).add ((Poly.const 1).within _)
  have val := Long.read input.snd (fun p => Nat.le_of_lt (p.1.hz.2 _ p.2.property)) bw
  have r := d.pow2.cast.member Finish.z
  have l := (Fast.id (n:=Finish.n) Finish.raw).snd.work backBudget
  exact (l.collect (f := fun (x : Finish) v => v / radix x.n) (w := fun (x : Finish) _ => (x.b+1))
    (val.div r).code (scan_size (fun (x : Finish) => x.hz.1))).both
    (l.collect (f := fun (x : Finish) v => v % radix x.n) (w := fun (x : Finish) _ => (x.b+1))
    (val.mod r).code (scan_size (fun (x : Finish) => x.hz.1)))

end MSSC.Wide
