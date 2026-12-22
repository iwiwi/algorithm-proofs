module
public import Reach.Addr

@[expose] public section

/-! Generate a dyadic traversal as a difference list. Each
visit contributes at most one position to the output. -/
namespace Reach.Code
open _root_.Reach.Dyadic Contours

def listCells : Nat → Nat → List Cell → List Cell
  | 0,b,T => (b,0)::T
  | k+1,b,T => (b,k+1)::listCells k b (listCells k (b+2^k) T)

theorem list_eq (h b T) : listCells h b T = Dyadic.all h b ++ T := by
  induction h generalizing b T with
  | zero => rfl
  | succ h ih => simp [listCells,Dyadic.all,ih]

def walk (l r : Nat) : Nat → Nat → List Cell → List Cell
  | 0,b,T => if contains l r b 0 then (b,0)::T else T
  | k+1,b,T =>
    if contains l r b (k+1) then (b,k+1)::T
    else if apart l r b (k+1) then T
    else walk l r k b (walk l r k (b+2^k) T)

theorem walk_eq (l r h b T) : walk l r h b T = Dyadic.select l r h b ++ T := by
  induction h generalizing b T with
  | zero => simp [walk,select]; split <;> rfl
  | succ h ih =>
    simp only [walk,select,ih]
    split <;> try rfl
    split <;> simp

def inventory (L : Pieces) : List (Key L) :=
  (List.finRange L.length).flatMap (fun a =>
    (listCells (depth (L.get a)) 0 []).map (fun e => (a,e)))

theorem inventory_eq (L) : inventory L = stock L := by
  simp [inventory,stock,list_eq]

end Reach.Code
