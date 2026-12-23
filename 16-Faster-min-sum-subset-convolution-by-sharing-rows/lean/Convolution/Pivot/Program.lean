module

public import Convolution.Pivot.Loop

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! An explicit polynomial-time computation on the matrix of
short equations. No long inputs are needed to choose its rows. -/

namespace MSSC.Pivot

variable {I A U : Type} [Model A] [Model U] [Sized U]
    {n m : I → Nat} {x : I → A} {l : I → List U} {f : I → U → Vec} {d : I → U}

def program (hm : Param n x m) (hl : Known n x l) (hd : Known n x d)
    (ok : ∀ i, SmallRows (m i) (f i) (l i))
    (matrix : Known (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => row (m p.1) (f p.1 p.2.val))) :
    Fast n x (fun i => keep (m i) (f i) (l i)) := by
  let s i y := pack (m i) (choose (m i) (f i) y)
  have h : Fast n x (fun i => s i (l i)) := by
    apply walk l (fun _ => id) s (hl.change fun i => by simp) hd
      ((Fast.nil x _).pair (Fast.nil x U))
    let N (p : visits l) := n p.1
    let X (p : visits l) := (x p.1,here p,s p.1 (later p))
    let Y (p : visits l) := choose (m p.1) (f p.1) (later p)
    let k (p : visits l) : AtList l := ⟨p.1,here p,at_item p⟩
    have a := Fast.id (n:=N) X
    have g := matrix.pull k
    have u : Known N X (fun p => row (m p.1) (f p.1 (here p))) :=
      ⟨(a.fst.pair a.snd.fst).feed g.fast,g.small⟩
    have hv : ∀ p, Good (m p.1) (Y p).1 := fun p =>
      (selector (f:=f p.1) (as:=later p) (m:=m p.1)
        fun y hy => ok _ y (List.mem_of_mem_drop hy)).rows
    have hp : Param N X (fun p => m p.1) := (hm.pull Sigma.fst).attach _
    exact extend (s:=Y) (f:=fun p => f p.1) hp a.snd.snd hv a.snd.fst u
      (fun p => ok _ _ (at_item p))
  exact h.snd

end MSSC.Pivot
