module

public import Convolution.Transform.Prices

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Build the input tables of every child by traversing both spectra. -/

namespace MSSC.Shifts

variable {A I : Type} [Model A] {n w j : I → Nat} {d : I → A} {v : I → Grid}

def copy_row (hw : Known n d w) (hj : Known n d j) (hv : Fast n d v)
    (sv : ShortTable n v) (off : ∀ i t, w i ≤ t → v i (j i,t)=0) :
    Work n d (fun i => line (v i) (j i)) w := by
  apply hw.tab off
  exact (hv.member _).read (sv.pull Sigma.fst) ((hj.member _).pair hw.indices)

theorem spectrum_zero {h l s k t : Nat} (f : Nat → Int) (ht : 2*(2*l) ≤ t) :
    spectrum h l s f (k,t) = 0 :=
  by
    unfold spectrum applyRows array
    apply support_off
    exact fun a => Nat.not_lt_of_le ht (mem_grid.mp a).2

namespace Plan

def entries (a : Plan) :=
  (List.range (height a.p)).map fun j => (next a.p,line a.x j,line a.y j)

def enumerate : Work cap data entries size := by
  let z := fun a : Plan => (a.x,a.y)
  let X a := (a.data,z a)
  let l (a : Plan) := List.range (height a.p)
  have hh := H.attach z
  have e : Work cap X l size :=
    hh.range.weaken fun a => Nat.le_mul_of_pos_right _ a.pos
  have j := hh.indices
  have u := (Fast.id (n := cap) X).snd.member l
  have row := (W.attach z).member l
  have a := copy_row row j u.fst (sx.pull Sigma.fst)
    (fun _ _ ht => spectrum_zero _ ht)
  have b := copy_row row j u.snd (sy.pull Sigma.fst)
    (fun _ _ ht => spectrum_zero _ ht)
  have p := (((T.attach z).member l).fast.work _).both (a.both b)
  apply pair_work.save
  apply e.collect (f := fun a j => (next a.p,line a.x j,line a.y j))
    (w := fun a _ => a.w) p
  apply ((Within.refl cap size).times 2).mono
  intro a
  rw [mass_const,List.length_range,size,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by have := a.pos; omega)

theorem entries_eq (a : Plan) (ha : a.split = true) : a.entries = a.calls.map data := by
  simp only [entries,calls,ha,↓reduceIte,List.map_map,Function.comp_def,child,
    of_decide_eq_true ha,↓reduceDIte,data]

def down : Work cap data (fun a => a.calls.map data) bill := by
  apply test.branch
  · exact ((enumerate.budget area_bound).pull Subtype.val).change
      fun a => entries_eq _ a.property
  · exact ((Fast.nil _ _).work _).change fun a => by simp [calls,a.property]

end Plan
end MSSC.Shifts
