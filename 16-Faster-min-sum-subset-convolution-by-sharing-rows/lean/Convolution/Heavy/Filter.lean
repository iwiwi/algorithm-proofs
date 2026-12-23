module

public import Convolution.Heavy.Test

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Filter once for each near value and once for the complement.
Refreshing the active list after computing a minimum uses two tests. -/

namespace MSSC.Heavy.Tests

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Digit}
    {s : I → Mask} {a : I → Item} {l : I → List Item} {z : I → Table}

def part (h : Tests n x q s l z) (d : Int) (hd : d ∈ shifts) :
    Batch n x (fun i => sectionAt (l i) (q i).val (z i (s i)) d)
      (fun i => (l i).length) := by
  have hf := (h.member l).test (h.row.short.arg x) (fun p => p.2.property) d hd
  have g := (Batch.fast h.row.get).filter (f:=fun i a => decide ((q i).val a=z i (s i)+d)) hf
  exact ⟨g.code.finish (first (Fast.id _)),((Poly.const 1).within _).mono fun _ =>
    List.length_take_le ..⟩

def thin (h : Tests n x q s l z) :
    Batch n x (fun i => shrink (l i) (q i).val (z i (s i)))
      (fun i => (l i).length) := by
  have hf := (h.member l).closeTest (h.row.short.arg x) (fun p => p.2.property)
  have far := (Batch.fast h.row.get).filter (f:=fun i a => !near ((q i).val a) (z i (s i))) hf.not
  have u := (h.part 1 (by decide)).append ((h.part 2 (by decide)).append (.nil _ _ _))
  have v := (h.part (-1) (by decide)).append ((h.part 0 (by decide)).append u)
  apply (far.append ((h.part (-2) (by decide)).append v)).change
  intro i
  simp only [shrink,distant,shifts,List.flatMap_cons,List.flatMap_nil]

def retain (h : Tests n x q s l z) (ha : Known n x a) (hm : ∀ i, a i ∈ l i) :
    Batch n x (fun i => (q i).keep (z i (s i)) (a i)) (fun _ => 1) := by
  have e := h.test ha hm 0 (by decide)
  have f := h.test ha hm 1 (by decide)
  have put (d : Int) : Fast n x (fun i => [(a i).mark d]) :=
    (ha.fast.fst.pair (ha.fast.snd.fst.pair (.lit _ d))).cons (.nil _ _)
  refine ⟨(e.choose (put 0) (f.choose (put 1) (.nil _ _))).change ?_,.by_le ?_⟩
  · intro i; simp [Digit.keep]
  · intro i; have := Digit.keep_length (q i) (z i (s i)) (a i); omega

def next (h : Tests n x q s l z) :
    Batch n x (fun i => (l i).flatMap ((q i).keep (z i (s i))))
      (fun i => (l i).length) := by
  apply (Batch.fast h.row.get).flat (w:=fun _ _ => 1)
    ((h.member l).retain (h.row.short.arg x) fun p => p.2.property)
  simp only [mass_const,Nat.mul_one]
  exact .refl _ _

end MSSC.Heavy.Tests
