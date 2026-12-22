module

public import RangeMode.SiftStream

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Format

def cells (p : Format) := p.size*(1+p.a)
def table (p : Format) : Mem :=
  pack (1+p.a) fun c => Packed.Plan.record (p.read c)
def consult (p : Format) (m : Mem) (c : Nat) :=
  readRow (view m (c*(1+p.a)))

theorem consult_eq {p : Format} {m : Mem} {c : Nat}
    (hm : Agrees p.cells m p.table) (hc : c < p.size) : p.consult m c = p.read c := by
  have hh := pack_at hm hc
  rw [consult,readRow,Packed.Plan.rec_len hh]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map,List.getElem_range]
  exact Packed.Plan.rec_elem hh (by rw [read_len]; exact len_le hc) hi

def visit (p : Format) (m : Mem) (w : Stream) (i : Nat) :=
  lift (i*p.n) ((w i).flatMap (p.consult m))

theorem visit_eq {p : Format} {m : Mem} {i n : Nat} {w : Stream} {S : Mask}
    (hm : Agrees p.cells m p.table) (h : Fits p n S w) (hi : i < n) :
    p.visit m w i = lift (i*p.n) (row p.n S i) := by
  rw [visit,← (h i hi).2.1,contents]
  congr 1
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun _ hc => consult_eq hm ((h i hi).1 _ hc)))

def gather (p : Format) (m : Mem) (w : Stream) (n : Nat) : Work (List Nat) :=
  let xs := (List.range n).flatMap (p.visit m w)
  ⟨xs,128*(used n w + xs.length)⟩

theorem gather_eq {p : Format} {m : Mem} {n : Nat} {w : Stream} {S : Mask}
    (hm : Agrees p.cells m p.table) (h : Fits p n S w) :
    (p.gather m w n).val = (List.range (n*p.n)).filter S := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    have he := visit_eq hm h (Nat.lt_succ_self n)
    have hf := ih (fun i hi => h i (by omega))
    simp only [gather,List.range_succ,List.flatMap_append,List.flatMap_singleton,he,
      Nat.succ_mul,List.range_add,List.filter_append,List.filter_map] at hf ⊢
    rw [hf]; rfl

end Format

def compete (f : Vec) : List Nat → Work Nat
  | [] => ⟨0,4⟩
  | x :: xs =>
    let y := compete f xs
    ⟨if f x ≤ f y.val then y.val else x, y.time+2048⟩

theorem compete_ok (f : Vec) (xs : List Nat) :
    let v := compete f xs
    v.time = 4+2048*xs.length ∧ (∀ x ∈ xs, f x ≤ f v.val) := by
  induction xs with
  | nil => simp [compete]
  | cons x xs ih =>
    dsimp only at ih
    dsimp only [compete,List.length_cons]
    constructor
    · omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hh
    · split <;> omega
    · have := ih.2 _ hh; split <;> omega

def winner (p : Format) (m : Mem) (w : Stream) (n : Nat) (f : Vec) :=
  let r := p.gather m w n
  Work.charge r.time (compete f r.val)

theorem winner_ok {p : Format} {m : Mem} {n : Nat} {w : Stream} {S : Mask}
    (hm : Agrees p.cells m p.table) (hw : Fits p n S w) (f : Vec) :
    let v := winner p m w n f
    v.time = 128*used n w + 4 + 2176*weight (n*p.n) S ∧
      ∀ x < n*p.n, S x → f x ≤ f v.val := by
  have he := Format.gather_eq hm hw
  obtain ⟨ht,hg⟩ := compete_ok f (p.gather m w n).val
  refine ⟨?_,fun x hx hs => hg _ (by rw [he]; exact List.mem_filter.mpr ⟨List.mem_range.mpr hx,hs⟩)⟩
  rw [show weight (n*p.n) S = (p.gather m w n).val.length by rw [he,list_count]]
  change 128*(used n w+(p.gather m w n).val.length)+(compete f (p.gather m w n).val).time = _
  omega

end RangeMode.Sift
