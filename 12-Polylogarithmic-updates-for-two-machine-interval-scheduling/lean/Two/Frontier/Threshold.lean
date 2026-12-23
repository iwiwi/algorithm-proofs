module

public import Two.Frontier.LabelPack

@[expose] public section

variable {δ : Nat}

namespace Two.Label

open Machine Cell

/-! An extra field for optional output. A positive mathematical index
stands for the preceding symbol. At run time there is only a symbol or
nil. No arithmetic on the indices is available. -/

def mark : Nat → Cell
  | 0 => nil
  | i+1 => sym i

def peak : List Ticket → Nat
  | [] => 0
  | e :: l => if e.role = 1 then max (e.job.l+1) (peak l) else peak l

theorem peak_append (l r : List Ticket) : peak (l++r) = max (peak l) (peak r) := by
  induction l with
  | nil => simp [peak]
  | cons t l ih => simp only [List.cons_append,peak,ih]; split <;> omega

variable {I : Type} {D : Context I} {a b m : I → Nat} {l : I → List Ticket}

def markLE (x : Fast δ D (fun i => mark (a i))) (y : Fast δ D (fun i => mark (b i))) :
    Test δ D (fun i => a i ≤ b i) := by
  refine ⟨fun i => num (if a i ≤ b i then 1 else 0),?_,
    fun i g => by simp [g],fun i g => by simp [g]⟩
  have u := x.isNil.iff (q:=fun i => a i = 0) (fun i => by cases a i <;> simp [mark])
  have v := y.isNil.iff (q:=fun i => b i = 0) (fun i => by cases b i <;> simp [mark])
  apply u.choose
  · intro J E f r h
    exact (Word.int E 1).read.eq fun j => by simp [h j]
  intro J E f r h
  apply (v.atCtx r).choose
  · intro K F g s p
    exact (Word.int F 0).read.eq fun j => by simp [p j,h (g j)]
  intro K F g s p
  apply (((x.atCtx r).atCtx s).both ((y.atCtx r).atCtx s)).unary .order (Poly.size F)
  intro j
  have t := h (g j)
  have u := p j
  cases ea : a (f (g j)) with
  | zero => exact (t ea).elim
  | succ i =>
    cases eb : b (f (g j)) with
    | zero => exact (u eb).elim
    | succ k =>
      simp only [Nat.succ_le_succ_iff,mark]
      exact .order

def maxMark (x : Fast δ D (fun i => mark (a i))) (y : Fast δ D (fun i => mark (b i))) :
    Fast δ D (fun i => mark (max (a i) (b i))) :=
  ((markLE x y).ite y x).eq fun i => by
    split
    next e => rw [Nat.max_eq_right e]
    next e => rw [Nat.max_eq_left (by omega)]

def readPeak (v : Stream δ D m l (fun _ => Ticket.cell)) (small : ∀ i, Small (l i)) :
    Work δ D m (fun i => mark (peak (l i))) := by
  apply v.foldRight δ (fun _ r => mark (peak r)) ((Fast.nil D).weaken v.read.pos) (fun _ _ => 1)
  · simpa using v.size
  intro J E f r ls rs x g y z
  have w := seenTicket y (fun j => small (f j) _ (by rw [g j]; exact List.mem_append_right _ (.head _)))
  have u := w.role.eqNat (m:=fun _ => 1) (Word.int E 1)
  have a : Fast δ E (fun j => mark ((x j).job.l+1)) := (seenStart (j:=fun j => (x j).job)
    (show Fast δ E (fun j => rawJob (x j).job) from by unfold Ticket.cell at y; exact y.right)).value
  exact (u.ite (maxMark a z) z).eq fun j => by
    change (if (x j).role = 1 then _ else _) = _
    rw [peak]
    split <;> rfl

end Two.Label
