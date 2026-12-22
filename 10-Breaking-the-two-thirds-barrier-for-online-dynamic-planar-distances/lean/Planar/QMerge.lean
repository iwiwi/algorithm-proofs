module
public import Planar.QChart

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout Planar.Credit

variable {p : Piece} {k : Phase} {d t : Nat}

theorem total_append {T : Type} (w : T → Nat) (xs ys : List T) :
    total w (xs++ys) = total w xs+total w ys := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp only [List.cons_append,total,ih,Nat.add_assoc]

theorem sum_total {I J : Type} {n m} (a : Index I n) (b : Index J m) (w : (I ⊕ J) → Nat) :
    total w (a.sum b).list =
    total (fun x => w (.inl x)) a.list + total (fun y => w (.inr y)) b.list := by
  let l : List (I ⊕ J) := a.list.map Sum.inl
  let r : List (I ⊕ J) := b.list.map Sum.inr
  have good : (l++r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨map_nodup a.unique (fun _ _ => Sum.inl.inj),
      map_nodup b.unique (fun _ _ => Sum.inr.inj),?_⟩
    intro u x v y eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp y
    contradiction
  have e : (a.sum b).list.Perm (l++r) := by
    apply perm_of_unique (a.sum b).unique good
    rintro (x|y) <;> simp [l,r,a.all,b.all,(a.sum b).all]
  rw [total_perm e,total_append,total_map,total_map]

namespace Division

variable (s : p.Split k) (l : Division (s.piece false)) (r : Division (s.piece true))

def joined : l.I ⊕ r.I → Piece
  | .inl i => l.child i
  | .inr i => r.child i

noncomputable def embed : ∀ i, Chart p (joined s l r i)
  | .inl i => (s.chart false).compose (l.atChild i)
  | .inr i => (s.chart true).compose (r.atChild i)

def address : ∀ b : Bool, (s.piece b).D → l.I ⊕ r.I
  | false, e => .inl (l.host e)
  | true, e => .inr (r.host e)

theorem covers (i) (d : (s.piece i).D) :
    ∃ u, (embed s l r (address s l r i d)).d u = (s.chart i).d d := by
  cases i with
  | false => exact ⟨l.localDart _,congrArg (s.chart false).d (l.place d)⟩
  | true => exact ⟨r.localDart _,congrArg (s.chart true).d (r.place d)⟩

theorem seam (i j) (ne : i ≠ j) (x y)
    (eq : (embed s l r i).v x = (embed s l r j).v y) :
    (joined s l r i).active x := by
  rcases i with i|i <;> rcases j with j|j
  · exact l.meet (fun h => ne (congrArg Sum.inl h)) x y ((s.chart false).unique _ _ eq)
  · exact (l.atChild i).inheritMark x
      (s.shared (by decide : false ≠ true) (x:=(l.atChild i).v x) (y:=(r.atChild j).v y) eq)
  · exact (r.atChild i).inheritMark x
      (s.shared (by decide : true ≠ false) (x:=(r.atChild i).v x) (y:=(l.atChild j).v y) eq)
  · exact r.meet (fun h => ne (congrArg Sum.inr h)) x y ((s.chart true).unique _ _ eq)

noncomputable def merge : Division p :=
  ⟨l.I ⊕ r.I,l.len+r.len,l.idx.sum r.idx,joined s l r,embed s l r,
    fun d => address s l r _ (s.localDart d),
    fun d => covers s l r _ (s.localDart d),seam s l r _ _⟩

noncomputable def sum (C : Division p) (w : Piece → Nat) :=
  total (fun i => w (C.child i)) C.idx.list

theorem merge_sum (w : Piece → Nat) :
    (merge s l r).sum w = l.sum w + r.sum w :=
  sum_total l.idx r.idx (fun i => w (joined s l r i))

theorem one (p : Piece) (w : Piece → Nat) : (single p).sum w = w p := by
  change (w p + 0) = w p
  rfl

end Division

namespace Frontier

noncomputable def pack : {p : Piece} → {k : Phase} → Frontier d t p k → Division p
  | p,_,.stop _ => Division.single p
  | _,_,.branch _ s l r => Division.merge s l.pack r.pack

theorem len (u : Frontier d t p k) : u.pack.len = u.leaves := by
  induction u with
  | stop => rfl
  | branch _ _ _ _ l r => rw [leaves,←l,←r]; rfl

theorem size (u : Frontier d t p k) : u.pack.sum (mass t) = u.exposed := by
  induction u with
  | stop => exact Division.one _ _
  | branch _ _ _ _ l r => rw [pack,Division.merge_sum,l,r,exposed]

theorem proper (u : Frontier d t p k) (start : p.holes ≤ room k) :
    ∀ i, fits (u.pack.child i) d t ∧ (u.pack.child i).holes ≤ 50 := by
  induction u with
  | @stop p k h =>
    intro i
    exact ⟨h,Nat.le_trans start (show room k ≤ 50 by cases k <;> decide)⟩
  | @branch p k _ s l r il ir =>
    rw [pack]
    rintro (i|i)
    · exact il (holes s false start) i
    · exact ir (holes s true start) i

end Frontier

end Planar.QPiece
