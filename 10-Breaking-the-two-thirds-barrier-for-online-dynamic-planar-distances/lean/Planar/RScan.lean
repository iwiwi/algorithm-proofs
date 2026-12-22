module
public import Planar.RPair

@[expose] public section

namespace Planar.RTrace
open Planar.QCircuit Planar.QCircuit.Layout Planar.QPiece
open scoped Classical

variable {V E : Type} {a b v y : V} {δ : V → V → Nat}
   {shown : V → Prop} {G : Graph V E} {w : E → Nat} {k : Nat}

def maxWalk (f : V → Bool) (d : V → Nat) (y : V) : List V → V
  | [] => y
  | x::xs => maxWalk f d (if f x && decide (d y < d x) then x else y) xs

theorem maxWalk_good (f : V → Bool) (d : V → Nat) (y : V) (L : List V) (g : f y = true) :
    let z := maxWalk f d y L
    f z = true ∧ (z = y ∨ z ∈ L) ∧ d y ≤ d z ∧
      ∀ x ∈ L, f x = true → d x ≤ d z := by
  induction L generalizing y with
  | nil => simp [maxWalk,g]
  | cons x xs ih =>
    dsimp only [maxWalk]
    split
    · rename_i t
      simp at t
      obtain ⟨h,p,q,r⟩ := ih x t.1
      refine ⟨h,.inr (List.mem_cons.mpr p),Nat.le_trans (Nat.le_of_lt t.2) q,?_⟩
      intro i hi e
      rcases List.mem_cons.mp hi with rfl|m
      · exact q
      · exact r i m e
    · rename_i t
      simp at t
      obtain ⟨h,p,q,r⟩ := ih y g
      refine ⟨h,p.imp_right (List.mem_cons_of_mem _),q,?_⟩
      intro i hi e
      rcases List.mem_cons.mp hi with rfl|m
      · exact Nat.le_trans (t e) q
      · exact r i m e

structure View (V : Type) where
  left : V → Nat
  right : V → Nat
  back : V → Nat

namespace View
variable (l : View V) (v : V)

def matchesBoth (y : V) :=
  decide (l.left v = l.left y + l.back y ∧ l.right v = l.right y + l.back y)
def firstVisible (L : List V) := maxWalk (l.matchesBoth v) l.back v L

structure RightFor (a b : V) (δ : V → V → Nat) (shown : V → Prop) : Prop where
  showA : shown a
  showB : shown b
  showV : shown v
  left_at : ∀ u, shown u → l.left u = δ a u
  right_at : ∀ u, shown u → l.right u = δ b u
  back_at : ∀ u, shown u → l.back u = δ u v

variable {l v}

theorem RightFor.match_iff (p : l.RightFor v a b δ shown) (h : shown y) :
    l.matchesBoth v y = true ↔ Common δ a b v y := by
  simp [matchesBoth,p.left_at _ p.showV,p.right_at _ p.showV,
      p.left_at _ h,p.right_at _ h,p.back_at _ h,Common,Via]

theorem RightFor.first (p : l.RightFor v a b δ shown)
    (zero : δ v v = 0) {L : List V} (cover : ∀ x, x ∈ L ↔ shown x) :
    First δ shown a b v (l.firstVisible v L) := by
  have start := (p.match_iff p.showV).mpr (by simp [Common,Via,zero])
  obtain ⟨g,e,_,maximal⟩ := maxWalk_good _ l.back _ L start
  have h : shown (maxWalk (l.matchesBoth v) l.back v L) := by
    rcases e with q|q
    · rw [q]; exact p.showV
    · exact (cover _).mp q
  refine ⟨h,(p.match_iff h).mp g,fun u m q => ?_⟩
  rw [firstVisible,←p.back_at _ m,←p.back_at _ h]
  exact maximal _ ((cover _).mpr m) ((p.match_iff m).mpr q)

end View

theorem end_arc (path : Walk G w a y k) (ne : a ≠ y) :
    ∃ e, G.head e = y ∧ G.tail e ≠ y ∧ ∃ j, Walk G w a (G.tail e) j ∧ j + w e ≤ k := by
  induction path with
  | nil => contradiction
  | @cons y c e r ih =>
    by_cases last : G.head e = y
    · exact ⟨e,last,ne,0,.nil _,by omega⟩
    obtain ⟨z,p,q,t,h,u⟩ := ih last
    exact ⟨z,p,q,_,.cons e h,by omega⟩

end Planar.RTrace
