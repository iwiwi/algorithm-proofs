module
public import Planar.SWord

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell

universe u v
variable {I : Type u} {J : Type v} {G : Ctx I} {x y z : I → Int}
    {a b c : I → Nat} {d : I → Bool} {X : I → Cell}

theorem Num.const (G : Ctx I) (k : Int) : G.Num (fun _ => k) :=
  ⟨Paid.op G.here (.literal k) (Small.const _ _),Small.const _ (bits k)⟩

theorem Idx.const (G : Ctx I) (k : Nat) : G.Idx (fun _ => k) := Num.const G k
theorem Test.const (G : Ctx I) (k : Bool) : G.Test (fun _ => k) := by
  cases k
  · exact G.null
  · exact (Num.const G 1).1

theorem Word.use (h : G.Word x) (f : J → I) : (G.use f).Word (fun j => x (f j)) :=
  Small.use h f
theorem Count.use (h : G.Count a) (f : J → I) : (G.use f).Count (fun j => a (f j)) :=
  Small.use h f
theorem Num.use (h : G.Num x) (f : J → I) : (G.use f).Num (fun j => x (f j)) :=
  ⟨h.1.use f,h.2.use f⟩
theorem Idx.use (h : G.Idx a) (f : J → I) : (G.use f).Idx (fun j => a (f j)) :=
  ⟨h.1.use f,h.2.use f⟩
theorem Test.use (h : G.Test d) (f : J → I) : (G.use f).Test (fun j => d (f j)) :=
  Fast.use h f
theorem Idx.int (h : G.Idx a) : G.Num (fun i => a i) := h
theorem Idx.cast (h : G.Num (fun i => a i)) : G.Idx a := h

theorem Num.machine (h : G.Num x) (k : G.Num y) (p : Calc) (f : I → Cell)
    (e : ∀ i, p.out (x i) (y i) = f i) (s : G.Small (fun i => (f i).weight)) : G.Fast f := by
  have z := (Small.add h.2 k.2).add s
  have t := (Small.const G 1).add (z.mul z)
  have q : G.Small (fun i => (Op.math p).price (.pair (atom (x i)) (atom (y i)))) := by
    simpa only [Op.price,Op.out,hd,tl,val,e,Nat.pow_two] using t
  exact Fast.same (Paid.op (h.1.pair k.1) (.math p) q) e

theorem Num.calc (h : G.Num x) (k : G.Num y) (p : Calc)
    (e : ∀ i, p.out (x i) (y i) = .atom (z i)) (s : G.Word z) : G.Num z :=
  ⟨h.machine k p _ e s,s⟩

theorem Num.add (h : G.Num x) (k : G.Num y) : G.Num (fun i => x i+y i) :=
  h.calc k .add (fun _ => rfl) (h.2.add k.2)
theorem Num.sub (h : G.Num x) (k : G.Num y) : G.Num (fun i => x i-y i) :=
  h.calc k .sub (fun _ => rfl) (h.2.sub k.2)
theorem Num.mul (h : G.Num x) (k : G.Num y) : G.Num (fun i => x i*y i) :=
  h.calc k .mul (fun _ => rfl) (h.2.mul k.2)
theorem Num.div (h : G.Num x) (k : G.Num y) : G.Num (fun i => x i/y i) :=
  h.calc k .div (fun _ => rfl) (h.2.div k.2)
theorem Num.rem (h : G.Num x) (k : G.Num y) : G.Num (fun i => x i%y i) :=
  h.calc k .rem (fun _ => rfl) (h.2.rem k.2)
theorem Num.min (h : G.Num x) (k : G.Num y) : G.Num (fun i => min (x i) (y i)) :=
  h.calc k .min (fun _ => rfl) (h.2.select k.2 (by intro i;omega))
theorem Num.max (h : G.Num x) (k : G.Num y) : G.Num (fun i => max (x i) (y i)) :=
  h.calc k .max (fun _ => rfl) (h.2.select k.2 (by intro i;omega))

theorem bit_small (G : Ctx I) (f : I → Bool) : G.Small (fun i => (bit (f i)).weight) := by
  apply (Small.const _ (bits 1)).le
  intro i; cases f i
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem Num.lt (h : G.Num x) (k : G.Num y) : G.Test (fun i => decide (x i < y i)) :=
  h.machine k .lt _ (fun _ => rfl) (bit_small _ _)
theorem Num.eq (h : G.Num x) (k : G.Num y) : G.Test (fun i => decide (x i = y i)) :=
  h.machine k .eq _ (fun _ => rfl) (bit_small _ _)

theorem Num.natural (h : G.Num x) : G.Idx (fun i => (x i).toNat) :=
  Idx.cast (by simpa only [Int.toNat_of_nonneg,Int.toNat_eq_max] using h.max (Num.const G 0))

theorem Idx.add (h : G.Idx a) (k : G.Idx b) : G.Idx (fun i => a i+b i) :=
  cast (by simpa only [Int.natCast_add] using h.int.add k.int)
theorem Idx.mul (h : G.Idx a) (k : G.Idx b) : G.Idx (fun i => a i*b i) :=
  cast (by simpa only [Int.natCast_mul] using h.int.mul k.int)
theorem Idx.div (h : G.Idx a) (k : G.Idx b) : G.Idx (fun i => a i/b i) :=
  cast (by simpa only [Int.natCast_ediv] using h.int.div k.int)
theorem Idx.rem (h : G.Idx a) (k : G.Idx b) : G.Idx (fun i => a i%b i) :=
  cast (by simpa only [Int.natCast_emod] using h.int.rem k.int)
theorem Idx.sub (h : G.Idx a) (k : G.Idx b) : G.Idx (fun i => a i-b i) := by
  have r := (h.int.sub k.int).natural
  rwa [show (fun i => ((a i:Int) - b i).toNat) = (fun i => a i-b i) by funext;omega] at r

theorem Idx.lt (h : G.Idx a) (k : G.Idx b) : G.Test (fun i => decide (a i < b i)) := by
  simpa using h.int.lt k.int
theorem Idx.eq (h : G.Idx a) (k : G.Idx b) : G.Test (fun i => decide (a i = b i)) := by
  apply Fast.same (h.int.eq k.int)
  intro i; congr 1; apply Bool.eq_iff_iff.mpr; simp; omega

end Planar.SCPU.Ctx
