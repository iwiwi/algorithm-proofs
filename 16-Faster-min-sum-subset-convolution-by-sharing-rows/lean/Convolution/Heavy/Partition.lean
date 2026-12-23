module

public import Convolution.Heavy.Scan

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Construct the partition by zipping with a range and grouping by
integer quotient. -/

namespace MSSC.Heavy.Row

variable {A I : Type} [Model A] {n m : I → Nat} {x : I → A}
    {q : I → Digit} {s : I → Mask} {l : I → List Item}

def number (h : Row n x q s l) (hl : Known n x (fun i => (l i).length)) :
    Certified (Batch n x (fun i => numbered (l i)) (fun i => (l i).length))
      (ShortRows n (fun i => numbered (l i))) := by
  let t i := (l i).length
  have u : Work n x (fun i => numbered (l i)) t :=
    ((h.get.work t).both hl.range).thenDo ((Work.zip _ _).budget
      ((Within.refl _ _).add ((Poly.const 1).within _)))
  have e : Within n (fun i => (numbered (l i)).length) t :=
    .by_le fun _ => by simp [numbered,t]
  let a i := numbered (l i)
  have f := h.short.pull (fun z : AtList a => z.1)
  have g := (ShortRows.range h.small).pull (fun z : AtList a => z.1)
  exact ⟨⟨u,e⟩,Small.pair (f.at_mem (y:=fun p => p.2.val.1) fun p => (List.of_mem_zip p.2.property).1)
    (g.at_mem (y:=fun p => p.2.val.2) fun p => (List.of_mem_zip p.2.property).2)⟩

def partition (h : Row n x q s l) (hl : Known n x (fun i => (l i).length)) (hm : Known n x m) :
    Work n x (fun i => (ids (m i) (l i),pieces (m i) (l i))) (fun i => (l i).length) := by
  obtain ⟨a,e⟩ := h.number hl
  have g := e.arg x
  have v := (g.snd.div (hm.member _)).pair g.fst
  have z := a.map (f:=fun i => index (m i)) v.fast
  have u := (hl.div hm).add (.nat _ 1)
  apply Work.both
  · exact u.range.budget (((Within.refl _ _).add ((Poly.const 1).within _)).mono
      fun _ => Nat.add_le_add_right (Nat.div_le_self ..) _)
  · exact z.group (Small.fst (ShortRows.image (f:=fun i => index (m i)) v.small))

theorem id_short (h : Row n x q s l) (m : I → Nat) :
    ShortRows n (fun i => ids (m i) (l i)) :=
  ShortRows.range ((h.small.le (b:=fun i => (l i).length/m i)
    (fun _ => Nat.div_le_self ..)).add (.const 1))

theorem id_length (h : Row n x q s l) (m : I → Nat) :
    Small n (fun i => (ids (m i) (l i)).length) := by
  simp only [count_ids]
  exact (h.small.le (fun _ => Nat.div_le_self ..)).add (.const 1)

end MSSC.Heavy.Row
