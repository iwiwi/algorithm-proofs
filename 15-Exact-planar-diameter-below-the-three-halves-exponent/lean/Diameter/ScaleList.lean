module

public import Diameter.LeafPowers

@[expose] public section

/-!
# Price induction along the actual list of scales

The condition on remaining depth is maintained also at the last scale.
The last parent budget is needed separately since the final step jumps
directly to the tiny pieces.
-/

namespace Diameter.Analysis

open Planar.QCircuit Carve Opening

def nextLevel (B : Nat) : List Nat → Nat
  | [] => B^sizeExp low
  | x::_ => x*B^(2*Q)

def levels (B : Nat) : Nat → List Nat
  | 0 => []
  | j+1 =>
    let xs := levels B j
    nextLevel B xs :: xs

theorem nextLevel_eq (B j : Nat) : nextLevel B (levels B j) = target B (low+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [levels]
    change nextLevel B (levels B j) * B^(2*Q) = _
    rw [ih,target,target,←Nat.pow_add]
    exact congrArg (fun t => B^t) (show sizeExp (low+j) + 2*Q = sizeExp (low+(j+1)) from by
      unfold sizeExp Q;omega)

theorem levels_next (B j : Nat) : levels B (j+1) = target B (low+j)::levels B j := by
  rw [levels]
  dsimp only
  rw [nextLevel_eq]

def sizes (B W : Nat) :=
  switch B W (B^sizeExp high) (B^sizeExp (high+1)) (B^sizeExp (high+2)) ::
  (levels B (firstLevel B W-low) ++ [B^tiny])

theorem sizes_eq (B W : Nat) :
    sizes B W = target B (firstLevel B W) :: (levels B (firstLevel B W-low) ++ [B^tiny]) := by
  unfold sizes switch firstLevel jump
  split
  · rfl
  split <;> rfl

theorem levels_length (B r : Nat) : (levels B r).length = r := by
  induction r with
  | zero => rfl
  | succ j ih => simp only [levels,List.length_cons,ih]

theorem sizes_length (B W : Nat) : (sizes B W).length = (firstLevel B W-low+1)+1 := by
  simp only [sizes,List.length_cons,List.length_append,levels_length,List.length_nil]

variable {B k W n h f i d L z t N : Nat} {X Y F : Type} {G : Layout X Y}
  {face : Y → F} {g last : Layer G} {gs : List (Layer G)} {xs : List (Patch G)}
  {o : Origin G} {root : Patch G}

structure LastStep (root : Patch G) (last : Layer G) (B L h k d : Nat) : Prop where
  before : Budget root (target B low) L d (allowance h L) k (parents last)
  refine : Refines (B^tiny) L d (height k) last
  after : Budget root (B^tiny) L (d+height k) (allowance h L) k (children last)
  upto : d+height k ≤ L

variable (b : Space B k) (weight : Power B W weightPower)
    (S : G.Sphere face n h f) (size : MapSize B n h f)
    (sep : Power B L 20) (no : root.p.holes = 0)

include b weight S size sep no

theorem price_list (scale : low+i ≤ firstLevel B W) (live : d+(i+1)*height k ≤ L)
    (q : Chain root L (allowance h L) k (target B (low+i)) d xs
      (levels B i++[B^tiny]) (gs++[last])) :
    (∀ g ∈ gs, Priced o face (singleBlocks B W) n h f (n+h+f+1) k (B^middleBudget B W) g) ∧
    ∃ e, LastStep root last B L h k e := by
  have len : gs.length = i := by
    have e := q.length
    simp only [List.length_append,levels_length,List.length_cons,List.length_nil] at e
    omega
  induction i generalizing xs d gs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp only [levels,List.nil_append,Nat.add_zero] at q
    cases q with
    | cons p _ div rest =>
      rw [Nat.one_mul] at live
      exact ⟨fun _ e => (List.not_mem_nil e).elim,_,p,div,rest.head,live⟩
  | succ i ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      simp only [List.length_cons] at len
      simp only [levels_next,List.cons_append] at q
      cases q with
      | cons p _ div rest =>
        have e : d+height k+(i+1)*height k ≤ L := by
          rw [Nat.succ_mul (i+1)] at live
          omega
        obtain ⟨all,v⟩ := ih (by omega) e rest (by omega)
        refine ⟨?_,v⟩
        intro w m
        rcases List.mem_cons.mp m with rfl|u
        · have budget := sep.lift (d:=100) b.two (by decide)
          exact intermediate b weight S size sep (i:=low+i) (by omega) (by omega)
            no (budget.down (by omega)) (budget.down (by omega)) p div rest.head
        exact all w u

end Diameter.Analysis
