module
public import Planar.SSpace

@[expose] public section

namespace Planar.SCPU
open Planar.Target Planar.Credit

variable {n m k W K P B U Q J : Nat}

def args (s : Cell) (x y : Nat) := Cell.pair s (.pair (.nat x) (.nat y))

/-- Uniform procedures with private state. The peak convention counts
    reachable cells at call boundaries and all nodes allocated during
    a call. Queries return just their scalar and keep the old root.
    No upper bound on the length of the stream is used. -/
structure Account (g : Map n m k) (w : Weights m) (p : Program)
    (W capacity bank amend tariff query : Nat) where
  inv : Weights m → Cell → Nat → Prop
  tapeFits : arena [] (tape g w) capacity
  storage : ∀ w s b, inv w s b → arena [] s capacity
  start : ∃ s b t, b ≤ bank ∧ t ≤ capacity ∧ Run p.init (tape g w) s t ∧ inv w s b
  update : ∀ u s b, inv u s b → ∀ (e : Fin m) v, v ≤ W →
    ∃ z c t, t ≤ amend ∧ t+c ≤ tariff+b ∧ Run p.change (args s e.val v) z t ∧
      inv (set u e v) z c
  read : ∀ u s b, inv u s b → ∀ x y : Fin n, ∃ d t, t ≤ query ∧
    Run p.ask (args s x.val y.val) (Cell.nat (encode d)) t ∧ Exact (graph g) u x y d

def improvement : Prop :=
  ∀ density degree : Nat, ∃ (p : Program) (E C h : Nat), 0 < C ∧
    ∀ n, 2 ≤ n →
     let L := n.log2+2
     let F := C * L^h
     ∃ P B J U Q, P ≤ n^E*F ∧ B^23 ≤ n^24*F^23 ∧ J^23 ≤ n^17*F^23 ∧
       U^23 ≤ n^15*F^23 ∧ Q^23 ≤ n^15*F^23 ∧
       ∀ m k, m ≤ density*n → k ≤ n → ∀ g : Map n m k, spherical g →
         ∀ w : Weights m, (∀ e, w e ≤ n^degree) →
           Nonempty (Account g w p (n^degree) P B J U Q)

inductive Stream (p : Program) (J Q P : Nat) :
    Cell → List (Request n m) → List (Option Nat) → Nat → Prop where
  | stop (s : Cell) (room : arena [] s P) : Stream p J Q P s [] [] 0
  | edit {s e v z t xs ds w}
      (room : arena [] s P) (a : Run p.change (args s e.val v) z t) (h : t ≤ J)
      (r : Stream p J Q P z xs ds w) : Stream p J Q P s (.edit e v::xs) ds (t+w)
  | query {s x y d t xs ds w}
      (room : arena [] s P)
      (a : Run p.ask (args s x.val y.val) (.nat (encode d)) t) (h : t ≤ Q)
      (r : Stream p J Q P s xs ds w) : Stream p J Q P s (.ask x y::xs) (d::ds) (t+w)

variable {g : Map n m k} {w : Weights m} {p : Program}

theorem Account.run (a : Account g w p W P B J U Q)
    (xs : List (Request n m)) (l : ∀ x ∈ xs, Valid W x)
    {u : Weights m} {s b} (h : a.inv u s b) :
    ∃ ds t, Stream p J Q P s xs ds t ∧ t ≤ b+U*edits xs+Q*(xs.length-edits xs) ∧
      reply g u xs ds ∧ edits xs ≤ xs.length := by
  induction xs generalizing u s b with
  | nil => exact ⟨[],0,.stop s (a.storage u s b h),Nat.zero_le _,rfl,Nat.le_refl _⟩
  | cons r rs ih =>
    have valid := l r List.mem_cons_self
    have tail : ∀ x ∈ rs, Valid W x := fun _ m => l _ (List.mem_cons_of_mem _ m)
    cases r with
    | edit e v =>
      obtain ⟨z,c,t,m,o,k,g⟩ := a.update _ _ _ h e v valid
      obtain ⟨ds,w,f,y,r,d⟩ := ih tail g
      refine ⟨ds,t+w,.edit (a.storage _ _ _ h) k m f,?_,r,by simp [edits];omega⟩
      rw [edits,List.length_cons,Nat.mul_add,Nat.mul_one,
        show rs.length+1-(1+edits rs) = rs.length-edits rs by omega]
      omega
    | ask x y =>
      obtain ⟨d,t,c,m,k⟩ := a.read _ _ _ h x y
      obtain ⟨ds,w,f,u,r,q⟩ := ih tail h
      refine ⟨d::ds,t+w,.query (a.storage _ _ _ h) m c f,?_,⟨d,ds,rfl,k,r⟩,by simp [edits];omega⟩
      rw [edits,List.length_cons,show rs.length+1-edits rs = rs.length-edits rs+1 by omega,
        Nat.mul_succ]
      omega

theorem Account.correct (a : Account g w p W P B J U Q)
    (xs : List (Request n m)) (l : ∀ x ∈ xs, Valid W x) :
    ∃ s t ds j, Run p.init (tape g w) s t ∧ t ≤ P ∧ Stream p J Q P s xs ds j ∧
      j ≤ B+U*edits xs+Q*(xs.length-edits xs) ∧ reply g w xs ds := by
  obtain ⟨s,b,t,h,k,u,g⟩ := a.start
  obtain ⟨ds,j,y,le,r,_⟩ := a.run xs l g
  exact ⟨s,t,ds,j,u,k,y,by omega,r⟩

end Planar.SCPU
