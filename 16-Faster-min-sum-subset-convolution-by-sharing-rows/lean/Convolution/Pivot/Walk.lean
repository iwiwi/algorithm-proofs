module

public import Convolution.Pivot.Select

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Right folds whose list and state have concrete encodings. Each
step receives only the current item, the old state and its original
input. The list size here is polynomial in the selection parameter. -/

namespace MSSC.Pivot

variable {A B C I U : Type} [Model A] [Model B] [Model C] [Sized B]
    {n : I → Nat} {x : I → A} {l : I → List U} {d : I → B}

abbrev counts (l : I → List U) := fun i => (l i).length
abbrev visits (l : I → List U) := Tick (counts l)

def pos (p : visits l) := (l p.1).length - p.2.val - 1

theorem pos_lt (p : visits l) : pos p < (l p.1).length := by
  have h : p.2.val < (l p.1).length := p.2.isLt
  unfold pos
  omega

def here (p : visits l) := (l p.1)[pos p]'(pos_lt p)
def later (p : visits l) := (l p.1).drop ((l p.1).length-p.2.val)

theorem at_item (p : visits l) : here p ∈ l p.1 := List.getElem_mem ..

theorem more (p : visits l) : (l p.1).drop ((l p.1).length-(p.2.val+1)) =
    here p :: later p := by
  have h := pos_lt p
  rw [show (l p.1).length-(p.2.val+1) = pos p by unfold pos; omega,List.drop_eq_getElem_cons h]
  have k : p.2.val < (l p.1).length := p.2.isLt
  rw [show pos p + 1 = (l p.1).length - p.2.val by unfold pos; omega]
  rfl

def walk (l : I → List U) (f : I → U → B) (s : I → List U → C)
    (data : Known n x (fun i => (l i).map (f i))) (defaultVal : Known n x d)
    (start : Fast n x (fun i => s i []))
    (step : Fast (fun p : visits l => n p.1)
      (fun p => (x p.1, f p.1 (here p), s p.1 (later p)))
      (fun p => s p.1 (here p :: later p))) :
    Fast n x (fun i => s i (l i)) := by
  let r := counts l
  let st i j := s i ((l i).drop (r i-j))
  have h0 : Fast n x (fun i => st i 0) := start.change fun i => by simp [st,r,counts]
  have hr : Known n x r := data.length.change (fun _ => List.length_map _)
  have pp : Poly n r := by
    simpa only [List.length_map] using data.small.length
  let N := fun p : visits l => n p.1
  let X := fun p : visits l => (x p.1,p.2.val,st p.1 p.2.val)
  have hj : Known N X (fun p => p.2.val) := (Fast.id _).snd.fst.nat pp.tick
  have hw := ((hr.tick r st).sub hj).sub (.nat _ 1)
  have hl : Poly N (fun p => pos p) :=
    (pp.reindex Sigma.fst).mono fun p => Nat.le_of_lt (pos_lt p)
  have hh : Known N X (fun p => f p.1 (here p)) := by
    apply ((data.tick r st).nth hw.fast hl (defaultVal.tick r st)).change
    intro p
    change ((l p.1).map (f p.1)).getD (pos p) _ = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (pos_lt p)]
    rfl
  have body : Fast N X (fun p => st p.1 (p.2.val+1)) := by
    have e := (Fast.id (n:=N) X)
    apply ((e.fst.pair (hh.fast.pair e.snd.snd)).feed step).change
    intro p
    exact congrArg (s p.1) (more p).symm
  exact (Fast.iterate st hr.fast pp h0 body).change fun i => by simp [st,r,counts]

end MSSC.Pivot
