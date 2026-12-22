module
public import Planar.QBandRows

@[expose] public section

namespace Planar.QBox
open Planar.QCircuit Planar.QCircuit.Layout Planar.QOrder Planar.Credit
open scoped Classical
variable {p : Plane} (b : Bands p)

noncomputable def rectangles : Nat → List Nat → List Nat → List Box
  | 0,X,Y => levels b X Y
  | r+1,X,Y =>
    let T := pass b X Y
    if T = [] then levels b X Y else
    levels b X Y ++ (rectangles r T (left Y r) ++ rectangles r T (right Y r))

variable {b} {X Y : List Nat} {r : Nat}

theorem Data.finished (a : Data b X Y) (no : ∀ x ∈ X, ¬mixed b Y x) :
    Cover X Y p (levels b X Y) :=
  ⟨fun _ h => ⟨(a.colors h).1,(a.colors h).2.1⟩,
    fun _ x _ y => a.received x y (no _ x),fun _ h => (a.colors h).2.2⟩

theorem Data.cover (a : Data b X Y) (q : Block Y id r) : Cover X Y p (rectangles b r X Y) := by
  induction r generalizing X Y with
  | zero =>
    apply a.finished
    rintro i _ ⟨k,u,l,v,t,_⟩
    exact Nat.ne_of_lt t (terminal q u v)
  | succ r ih =>
    rw [rectangles]
    dsimp only
    split
    · rename_i t
      apply a.finished
      intro i h e
      have : i ∈ pass b X Y := mem_part.mpr ⟨h,e⟩
      rw [t] at this
      contradiction
    have l := ih (a.sub (pass_sub b (Y:=Y)) inside_left) (left_block q)
    have t := ih (a.sub (pass_sub b (Y:=Y)) inside_right) (right_block q)
    constructor
    · intro z h
      simp only [List.mem_append] at h
      rcases h with e|e|e
      · exact ⟨(a.colors e).1,(a.colors e).2.1⟩
      · exact ⟨List.Subset.trans (l.inside _ e).1 (pass_sub b (Y:=Y)),
          List.Subset.trans (l.inside _ e).2 inside_left⟩
      · exact ⟨List.Subset.trans (t.inside _ e).1 (pass_sub b (Y:=Y)),
          List.Subset.trans (t.inside _ e).2 inside_right⟩
    · intro i x j y
      by_cases h : mixed b Y i
      · have m : i ∈ pass b X Y := mem_part.mpr ⟨x,h⟩
        rcases sides y r with u|u
        · obtain ⟨z,f,g⟩ := l.complete _ m _ u
          exact ⟨z,by simp [f],g⟩
        · obtain ⟨z,f,g⟩ := t.complete _ m _ u
          exact ⟨z,by simp [f],g⟩
      · obtain ⟨z,f,g⟩ := a.received x y h
        exact ⟨z,by simp [f],g⟩
    · intro z h
      simp only [List.mem_append] at h
      exact h.elim (fun e => (a.colors e).2.2) (Or.elim · (l.safe z) (t.safe z))

theorem Data.sum (a : Data b X Y) (q : Block Y id r) :
    weight (rectangles b r X Y) ≤ 3*(X.length+Y.length)+3*r*(2*(pass b X Y).length+Y.length) := by
  induction r generalizing X Y with
  | zero =>
    rw [rectangles,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact levels_weight ..
  | succ r ih =>
    rw [rectangles]
    dsimp only
    split
    · exact Nat.le_trans (levels_weight ..) (Nat.le_add_right ..)
    have l := ih (a.sub (pass_sub b (Y:=Y)) inside_left) (left_block q)
    have t := ih (a.sub (pass_sub b (Y:=Y)) inside_right) (right_block q)
    have z := Nat.mul_le_mul_left (3*r) (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (a.splits q)) Y.length)
    rw [←sum_length Y r,Nat.mul_add 2,show ∀ a b c d : Nat, a+b+(c+d) = a+c+(b+d) from
      fun _ _ _ _ => by omega,Nat.mul_add (3*r),sum_length] at z
    unfold weight at *
    rw [QPiece.total_append,QPiece.total_append,Nat.mul_succ 3,Nat.add_mul (3*r)]
    apply Nat.add_le_add (levels_weight b X Y)
    have := sum_length Y r
    omega

theorem Data.dimension (a : Data b X Y) (q : Block Y id r) :
    weight (rectangles b r X Y) ≤ 6*(r+1)*(X.length+Y.length) := by
  have s : (pass b X Y).length ≤ X.length := List.length_filter_le _ _
  have t := a.sum q
  have u := Nat.mul_le_mul_left (3*r)
    (show 2*(pass b X Y).length+Y.length ≤ 2*(X.length+Y.length) by omega)
  rw [←Nat.mul_assoc,Nat.mul_right_comm 3 r 2,show 3*2=6 by decide] at u
  rw [Nat.mul_succ,Nat.add_mul]
  omega

end Planar.QBox
